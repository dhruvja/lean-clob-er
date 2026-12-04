import type { VercelRequest, VercelResponse } from "@vercel/node";
import crypto from "node:crypto";

const DEVNET_RPC = process.env.DEVNET_RPC_URL || "https://rpc.magicblock.app/devnet";
const DRIP_LAMPORTS = 50_000_000; // 0.05 SOL
const MAX_TARGET_BALANCE = 40_000_000;
const COOLDOWN_MS = 20_000;
const MAX_KEYS_TRACKED = 500;
const MAX_DRIPS_PER_WINDOW = 30;
const WINDOW_MS = 3_600_000;

// RFC 8410 PKCS#8 DER prefix for a 32-byte Ed25519 private seed
const ED25519_PKCS8_PREFIX = new Uint8Array([
  0x30, 0x2e, 0x02, 0x01, 0x00, 0x30, 0x05, 0x06,
  0x03, 0x2b, 0x65, 0x70, 0x04, 0x22, 0x04, 0x20,
]);
const SYSTEM_PROGRAM_ID = new Uint8Array(32); // 11111111111111111111111111111111
const B58_ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
const B58_MAP = new Int16Array(128).fill(-1);
for (let i = 0; i < B58_ALPHABET.length; i++) {
  B58_MAP[B58_ALPHABET.charCodeAt(i)] = i;
}

const lastDripByKey = new Map<string, number>();
let windowStart = Date.now();
let dripsInWindow = 0;

function concatBytes(parts: Uint8Array[]): Uint8Array {
  let total = 0;
  for (const p of parts) total += p.length;
  const out = new Uint8Array(total);
  let off = 0;
  for (const p of parts) {
    out.set(p, off);
    off += p.length;
  }
  return out;
}

function bytesEqual(a: Uint8Array, b: Uint8Array): boolean {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) {
    if (a[i] !== b[i]) return false;
  }
  return true;
}

function decodeBase58(input: string, expectedLen: number): Uint8Array | null {
  if (!input || input.length > 64) return null;
  let zeros = 0;
  while (zeros < input.length && input[zeros] === "1") zeros++;
  const size = Math.ceil(((input.length - zeros) * 733) / 1000) + 1;
  const b256 = new Uint8Array(size);
  let length = 0;
  for (let i = zeros; i < input.length; i++) {
    const code = input.charCodeAt(i);
    if (code >= 128) return null;
    let carry = B58_MAP[code] ?? -1;
    if (carry < 0) return null;
    let j = 0;
    for (let k = b256.length - 1; (carry !== 0 || j < length) && k >= 0; k--, j++) {
      carry += 58 * (b256[k] ?? 0);
      b256[k] = carry % 256;
      carry = Math.floor(carry / 256);
    }
    length = j;
  }
  let it = b256.length - length;
  while (it < b256.length && (b256[it] ?? 0) === 0) it++;
  const out = new Uint8Array(zeros + (b256.length - it));
  let idx = zeros;
  while (it < b256.length) out[idx++] = b256[it++] ?? 0;
  return out.length === expectedLen ? out : null;
}

function parseFunderKeypair(): { pubkey: Uint8Array; privKey: crypto.KeyObject } | null {
  const raw = process.env.DEVNET_FUNDER_SECRET?.trim();
  if (!raw) return null;
  try {
    const arr = JSON.parse(raw) as number[];
    if (!Array.isArray(arr) || arr.length !== 64) return null;
    const secret = Uint8Array.from(arr);
    const seed = secret.subarray(0, 32);
    const pubkey = secret.subarray(32, 64);
    const pkcs8 = concatBytes([ED25519_PKCS8_PREFIX, seed]);
    const privKey = crypto.createPrivateKey({
      key: Buffer.from(pkcs8),
      format: "der",
      type: "pkcs8",
    });
    const spki = new Uint8Array(crypto.createPublicKey(privKey).export({ format: "der", type: "spki" }));
    const derivedPub = spki.subarray(spki.length - 32);
    if (!bytesEqual(derivedPub, pubkey)) return null;
    return { pubkey, privKey };
  } catch {
    return null;
  }
}

async function rpcCall<T>(url: string, method: string, params: unknown[]): Promise<T> {
  const res = await fetch(url, {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }),
    signal: AbortSignal.timeout(12_000),
  });
  if (!res.ok) throw new Error(`RPC HTTP ${res.status}`);
  const json = (await res.json()) as { result?: T; error?: { message?: string; code?: number } };
  if (json.error) {
    throw new Error(json.error.message || `RPC error ${json.error.code ?? "unknown"}`);
  }
  return json.result as T;
}

function buildSignedTransferTx(
  fromPubkey: Uint8Array,
  privKey: crypto.KeyObject,
  toPubkey: Uint8Array,
  blockhashBytes: Uint8Array,
  lamports: number,
): Uint8Array {
  const ixData = new Uint8Array(12);
  const dv = new DataView(ixData.buffer);
  dv.setUint32(0, 2, true); // SystemInstruction::Transfer
  dv.setBigUint64(4, BigInt(lamports), true);

  const message = concatBytes([
    new Uint8Array([1, 0, 1]), // header: 1 signer, 0 ro signed, 1 ro unsigned (SystemProgram)
    new Uint8Array([3]), // 3 account keys
    fromPubkey,
    toPubkey,
    SYSTEM_PROGRAM_ID,
    blockhashBytes,
    new Uint8Array([1, 2, 2, 0, 1, 12]), // 1 ix, prog=2, accts=[0,1], dataLen=12
    ixData,
  ]);

  const sig = new Uint8Array(crypto.sign(null, message, privKey));
  return concatBytes([new Uint8Array([1]), sig, message]);
}

async function confirmSig(url: string, sig: string): Promise<void> {
  for (let i = 0; i < 25; i++) {
    const res = await rpcCall<{ value: Array<{ confirmationStatus?: string; err: unknown } | null> }>(
      url,
      "getSignatureStatuses",
      [[sig]],
    );
    const st = res?.value?.[0];
    if (st) {
      if (st.err) throw new Error(`Transaction failed: ${JSON.stringify(st.err)}`);
      if (st.confirmationStatus === "confirmed" || st.confirmationStatus === "finalized") {
        return;
      }
    }
    await new Promise((r) => setTimeout(r, 400));
  }
  throw new Error(`Confirmation timeout for ${sig}`);
}

export default async function handler(req: VercelRequest, res: VercelResponse) {
  if (req.method !== "POST") {
    return res.status(405).json({ ok: false, error: "Method not allowed" });
  }

  const allowedOrigin = process.env.ALLOWED_ORIGIN?.trim();
  if (allowedOrigin) {
    const origin = req.headers.origin;
    if (!origin || origin !== allowedOrigin) {
      return res.status(403).json({ ok: false, error: "Forbidden origin" });
    }
  }

  try {
    const body = (typeof req.body === "string" ? JSON.parse(req.body) : req.body) as {
      pubkey?: string;
    };
    const keyStr = body?.pubkey?.trim();
    if (!keyStr) {
      return res.status(400).json({ ok: false, error: "Missing pubkey" });
    }

    const targetBytes = decodeBase58(keyStr, 32);
    if (!targetBytes) {
      return res.status(400).json({ ok: false, error: "Invalid Solana pubkey" });
    }

    const now = Date.now();
    if (now - windowStart > WINDOW_MS) {
      windowStart = now;
      dripsInWindow = 0;
    }
    if (dripsInWindow >= MAX_DRIPS_PER_WINDOW) {
      return res.status(429).json({ ok: false, error: "Global demo faucet budget reached; retry later" });
    }

    const prev = lastDripByKey.get(keyStr) ?? 0;
    if (now - prev < COOLDOWN_MS) {
      return res.status(429).json({ ok: false, error: "Rate limited; wait a few seconds" });
    }

    if (lastDripByKey.size >= MAX_KEYS_TRACKED) {
      lastDripByKey.clear();
    }

    const balRes = await rpcCall<{ value: number }>(DEVNET_RPC, "getBalance", [
      keyStr,
      { commitment: "confirmed" },
    ]);
    const existing = balRes?.value ?? 0;
    if (existing >= MAX_TARGET_BALANCE) {
      return res.status(200).json({ ok: true, alreadyFunded: true, balance: existing });
    }

    const funder = parseFunderKeypair();
    if (funder) {
      if (bytesEqual(funder.pubkey, targetBytes)) {
        return res.status(400).json({ ok: false, error: "Cannot fund faucet wallet itself" });
      }
      const bhRes = await rpcCall<{ value: { blockhash: string } }>(
        DEVNET_RPC,
        "getLatestBlockhash",
        [{ commitment: "confirmed" }],
      );
      const bhBytes = decodeBase58(bhRes.value.blockhash, 32);
      if (!bhBytes) throw new Error("Invalid blockhash from RPC");

      const wireTx = buildSignedTransferTx(
        funder.pubkey,
        funder.privKey,
        targetBytes,
        bhBytes,
        DRIP_LAMPORTS,
      );
      const sig = await rpcCall<string>(DEVNET_RPC, "sendTransaction", [
        Buffer.from(wireTx).toString("base64"),
        { encoding: "base64", preflightCommitment: "confirmed" },
      ]);
      await confirmSig(DEVNET_RPC, sig);
      lastDripByKey.set(keyStr, now);
      dripsInWindow += 1;
      return res.status(200).json({ ok: true, sig, source: "funder", lamports: DRIP_LAMPORTS });
    }

    const airdropUrl = "https://api.devnet.solana.com";
    const sig = await rpcCall<string>(airdropUrl, "requestAirdrop", [keyStr, DRIP_LAMPORTS]);
    await confirmSig(airdropUrl, sig);
    lastDripByKey.set(keyStr, now);
    dripsInWindow += 1;
    return res.status(200).json({ ok: true, sig, source: "airdrop", lamports: DRIP_LAMPORTS });
  } catch (e) {
    return res.status(503).json({
      ok: false,
      error: `Devnet funding failed (${(e as Error).message}). Set DEVNET_FUNDER_SECRET in Vercel env vars for reliable funding.`,
    });
  }
}
