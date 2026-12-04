import type { VercelRequest, VercelResponse } from "@vercel/node";
import {
  Connection,
  Keypair,
  PublicKey,
  SystemProgram,
  Transaction,
  sendAndConfirmTransaction,
} from "@solana/web3.js";

const DEVNET_RPC = process.env.DEVNET_RPC_URL || "https://rpc.magicblock.app/devnet";
const DRIP_LAMPORTS = 50_000_000; // 0.05 SOL
const MAX_TARGET_BALANCE = 40_000_000;
const COOLDOWN_MS = 20_000;
const MAX_KEYS_TRACKED = 500;
const MAX_DRIPS_PER_WINDOW = 30;
const WINDOW_MS = 3_600_000;

const lastDripByKey = new Map<string, number>();
let windowStart = Date.now();
let dripsInWindow = 0;

function parseFunderKeypair(): Keypair | null {
  const raw = process.env.DEVNET_FUNDER_SECRET?.trim();
  if (!raw) return null;
  try {
    const arr = JSON.parse(raw) as number[];
    return Keypair.fromSecretKey(Uint8Array.from(arr));
  } catch {
    return null;
  }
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
    if (!body?.pubkey) {
      return res.status(400).json({ ok: false, error: "Missing pubkey" });
    }

    let target: PublicKey;
    try {
      target = new PublicKey(body.pubkey);
    } catch {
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

    const keyStr = target.toBase58();
    const prev = lastDripByKey.get(keyStr) ?? 0;
    if (now - prev < COOLDOWN_MS) {
      return res.status(429).json({ ok: false, error: "Rate limited; wait a few seconds" });
    }

    if (lastDripByKey.size >= MAX_KEYS_TRACKED) {
      lastDripByKey.clear();
    }

    const conn = new Connection(DEVNET_RPC, "confirmed");
    const existing = await conn.getBalance(target, "confirmed");
    if (existing >= MAX_TARGET_BALANCE) {
      return res.status(200).json({ ok: true, alreadyFunded: true, balance: existing });
    }

    const funder = parseFunderKeypair();
    if (funder) {
      const tx = new Transaction().add(
        SystemProgram.transfer({
          fromPubkey: funder.publicKey,
          toPubkey: target,
          lamports: DRIP_LAMPORTS,
        }),
      );
      const sig = await sendAndConfirmTransaction(conn, tx, [funder]);
      lastDripByKey.set(keyStr, now);
      dripsInWindow += 1;
      return res.status(200).json({ ok: true, sig, source: "funder", lamports: DRIP_LAMPORTS });
    }

    const airdropConn = new Connection("https://api.devnet.solana.com", "confirmed");
    const sig = await airdropConn.requestAirdrop(target, DRIP_LAMPORTS);
    await airdropConn.confirmTransaction(sig, "confirmed");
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
