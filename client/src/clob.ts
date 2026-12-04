import {
  Connection,
  PublicKey,
  SystemProgram,
  TransactionInstruction,
} from "@solana/web3.js";

export const PROGRAM_ID = new PublicKey("GF5cfoVEv2295XBYNrcv1qTe7FMrWsm58PDjxLGZZnya");
export const DELEGATION_PROGRAM_ID = new PublicKey("DELeGGvXpWV2fqJUhqcF5ZSYMS4JTLjteaAMARRSaeSh");
export const MAGIC_PROGRAM_ID = new PublicKey("Magic11111111111111111111111111111111111111");
export const MAGIC_CONTEXT_ID = new PublicKey("MagicContext1111111111111111111111111111111");

export const BASE_RPC_URL = "https://rpc.magicblock.app/devnet";
export const DEVNET_RPC_URL = "https://api.devnet.solana.com";
export const ROUTER_RPC_URL = "https://devnet-router.magicblock.app/";

export const ER_VALIDATORS = {
  eu: {
    identity: new PublicKey("MEUGGrYPxKk17hCr7wpT6s8dtNokZj5U2L57vjYMS8e"),
    fqdn: "https://devnet-eu.magicblock.app/",
  },
  asia: {
    identity: new PublicKey("MAS1Dt9qreoRMQ14YQuhg8UTZMMzDdKhmkZMECCzk57"),
    fqdn: "https://devnet-as.magicblock.app/",
  },
  us: {
    identity: new PublicKey("MUS3hc9TCw4cGC12vHNoYcCGzJG1txjgQLZWVoeNHNd"),
    fqdn: "https://devnet-us.magicblock.app/",
  },
} as const;

export const MARKET_SIZE = 1280;
export const MAX_TRADERS = 8;
export const MAX_ORDERS = 16;

export const SIDE_BID = 0;
export const SIDE_ASK = 1;

export interface TraderState {
  idx: number;
  owner: PublicKey;
  baseFree: bigint;
  baseLocked: bigint;
  quoteFree: bigint;
  quoteLocked: bigint;
}

export interface OrderState {
  slot: number;
  active: boolean;
  side: number;
  traderIdx: number;
  orderId: bigint;
  price: bigint;
  remaining: bigint;
  origQty: bigint;
}

export interface MarketState {
  initialized: number;
  bump: number;
  authority: PublicKey;
  nextOrderId: bigint;
  numTraders: number;
  totalTrades: bigint;
  totalBaseVol: bigint;
  totalQuoteVol: bigint;
  lastPrice: bigint;
  lastQty: bigint;
  lastSide: number;
  seq: bigint;
  traders: TraderState[];
  orders: OrderState[];
}

export function deriveMarketPda(authority: PublicKey, programId = PROGRAM_ID): [PublicKey, number] {
  return PublicKey.findProgramAddressSync([Buffer.from("clob"), authority.toBuffer()], programId);
}

export function deriveBufferPda(market: PublicKey, programId = PROGRAM_ID): [PublicKey, number] {
  return PublicKey.findProgramAddressSync([Buffer.from("buffer"), market.toBuffer()], programId);
}

export function deriveDelegationRecordPda(market: PublicKey): [PublicKey, number] {
  return PublicKey.findProgramAddressSync(
    [Buffer.from("delegation"), market.toBuffer()],
    DELEGATION_PROGRAM_ID,
  );
}

export function deriveDelegationMetadataPda(market: PublicKey): [PublicKey, number] {
  return PublicKey.findProgramAddressSync(
    [Buffer.from("delegation-metadata"), market.toBuffer()],
    DELEGATION_PROGRAM_ID,
  );
}

export function decodeMarket(data: Buffer | Uint8Array): MarketState {
  const buf = Buffer.from(data.buffer, data.byteOffset, data.byteLength);
  if (buf.length < MARKET_SIZE) {
    throw new Error(`Market buffer too small: ${buf.length} < ${MARKET_SIZE}`);
  }
  const initialized = buf.readUInt8(0);
  const bump = buf.readUInt8(1);
  const authority = new PublicKey(buf.subarray(8, 40));
  const nextOrderId = buf.readBigUInt64LE(40);
  const numTraders = Number(buf.readBigUInt64LE(48));
  const totalTrades = buf.readBigUInt64LE(56);
  const totalBaseVol = buf.readBigUInt64LE(64);
  const totalQuoteVol = buf.readBigUInt64LE(72);
  const lastPrice = buf.readBigUInt64LE(80);
  const lastQty = buf.readBigUInt64LE(88);
  const lastSide = buf.readUInt8(96);
  const seq = buf.readBigUInt64LE(104);

  const traders: TraderState[] = [];
  for (let i = 0; i < Math.min(numTraders, MAX_TRADERS); i++) {
    const off = 128 + i * 64;
    traders.push({
      idx: i,
      owner: new PublicKey(buf.subarray(off, off + 32)),
      baseFree: buf.readBigUInt64LE(off + 32),
      baseLocked: buf.readBigUInt64LE(off + 40),
      quoteFree: buf.readBigUInt64LE(off + 48),
      quoteLocked: buf.readBigUInt64LE(off + 56),
    });
  }

  const orders: OrderState[] = [];
  for (let i = 0; i < MAX_ORDERS; i++) {
    const off = 640 + i * 40;
    const active = buf.readUInt8(off) === 1;
    if (active) {
      orders.push({
        slot: i,
        active,
        side: buf.readUInt8(off + 1),
        traderIdx: buf.readUInt8(off + 2),
        orderId: buf.readBigUInt64LE(off + 8),
        price: buf.readBigUInt64LE(off + 16),
        remaining: buf.readBigUInt64LE(off + 24),
        origQty: buf.readBigUInt64LE(off + 32),
      });
    }
  }

  return {
    initialized,
    bump,
    authority,
    nextOrderId,
    numTraders,
    totalTrades,
    totalBaseVol,
    totalQuoteVol,
    lastPrice,
    lastQty,
    lastSide,
    seq,
    traders,
    orders,
  };
}

export function sumBalances(m: MarketState): { totalBase: bigint; totalQuote: bigint } {
  let totalBase = 0n;
  let totalQuote = 0n;
  for (const t of m.traders) {
    totalBase += t.baseFree + t.baseLocked;
    totalQuote += t.quoteFree + t.quoteLocked;
  }
  return { totalBase, totalQuote };
}

export function ixInitMarket(payer: PublicKey, market: PublicKey, bump: number, programId = PROGRAM_ID) {
  return new TransactionInstruction({
    programId,
    keys: [
      { pubkey: payer, isSigner: true, isWritable: true },
      { pubkey: market, isSigner: false, isWritable: true },
      { pubkey: SystemProgram.programId, isSigner: false, isWritable: false },
    ],
    data: Buffer.from([0, bump]),
  });
}

export function ixRegisterDeposit(
  authority: PublicKey,
  market: PublicKey,
  trader: PublicKey,
  baseAmt: bigint,
  quoteAmt: bigint,
  programId = PROGRAM_ID,
) {
  const data = Buffer.alloc(17);
  data.writeUInt8(1, 0);
  data.writeBigUInt64LE(baseAmt, 1);
  data.writeBigUInt64LE(quoteAmt, 9);
  return new TransactionInstruction({
    programId,
    keys: [
      { pubkey: authority, isSigner: true, isWritable: false },
      { pubkey: market, isSigner: false, isWritable: true },
      { pubkey: trader, isSigner: false, isWritable: false },
    ],
    data,
  });
}

export function ixPlaceOrder(
  trader: PublicKey,
  market: PublicKey,
  side: number,
  price: bigint,
  qty: bigint,
  programId = PROGRAM_ID,
) {
  const data = Buffer.alloc(18);
  data.writeUInt8(2, 0);
  data.writeUInt8(side, 1);
  data.writeBigUInt64LE(price, 2);
  data.writeBigUInt64LE(qty, 10);
  return new TransactionInstruction({
    programId,
    keys: [
      { pubkey: trader, isSigner: true, isWritable: false },
      { pubkey: market, isSigner: false, isWritable: true },
    ],
    data,
  });
}

export function ixCancelOrder(
  trader: PublicKey,
  market: PublicKey,
  orderId: bigint,
  programId = PROGRAM_ID,
) {
  const data = Buffer.alloc(9);
  data.writeUInt8(3, 0);
  data.writeBigUInt64LE(orderId, 1);
  return new TransactionInstruction({
    programId,
    keys: [
      { pubkey: trader, isSigner: true, isWritable: false },
      { pubkey: market, isSigner: false, isWritable: true },
    ],
    data,
  });
}

export function ixDelegateMarket(
  payer: PublicKey,
  market: PublicKey,
  validator?: PublicKey,
  programId = PROGRAM_ID,
) {
  const [buffer] = deriveBufferPda(market, programId);
  const [delRec] = deriveDelegationRecordPda(market);
  const [delMeta] = deriveDelegationMetadataPda(market);
  const data = validator ? Buffer.alloc(34) : Buffer.alloc(2);
  data.writeUInt8(4, 0);
  if (validator) {
    data.writeUInt8(1, 1);
    data.set(validator.toBytes(), 2);
  } else {
    data.writeUInt8(0, 1);
  }
  return new TransactionInstruction({
    programId,
    keys: [
      { pubkey: payer, isSigner: true, isWritable: true },
      { pubkey: market, isSigner: false, isWritable: true },
      { pubkey: programId, isSigner: false, isWritable: false },
      { pubkey: buffer, isSigner: false, isWritable: true },
      { pubkey: delRec, isSigner: false, isWritable: true },
      { pubkey: delMeta, isSigner: false, isWritable: true },
      { pubkey: SystemProgram.programId, isSigner: false, isWritable: false },
      { pubkey: DELEGATION_PROGRAM_ID, isSigner: false, isWritable: false },
    ],
    data,
  });
}

export function ixCommitMarket(payer: PublicKey, market: PublicKey, programId = PROGRAM_ID) {
  return new TransactionInstruction({
    programId,
    keys: [
      { pubkey: payer, isSigner: true, isWritable: true },
      { pubkey: market, isSigner: false, isWritable: true },
      { pubkey: MAGIC_PROGRAM_ID, isSigner: false, isWritable: false },
      { pubkey: MAGIC_CONTEXT_ID, isSigner: false, isWritable: true },
    ],
    data: Buffer.from([5]),
  });
}

export function ixCommitAndUndelegate(payer: PublicKey, market: PublicKey, programId = PROGRAM_ID) {
  return new TransactionInstruction({
    programId,
    keys: [
      { pubkey: payer, isSigner: true, isWritable: true },
      { pubkey: market, isSigner: false, isWritable: true },
      { pubkey: MAGIC_PROGRAM_ID, isSigner: false, isWritable: false },
      { pubkey: MAGIC_CONTEXT_ID, isSigner: false, isWritable: true },
    ],
    data: Buffer.from([6]),
  });
}

export interface DelegationStatus {
  isDelegated: boolean;
  fqdn?: string;
}

export function isAllowedErFqdn(fqdn: string): boolean {
  const norm = fqdn.replace(/\/+$/, "");
  return Object.values(ER_VALIDATORS).some((v) => v.fqdn.replace(/\/+$/, "") === norm);
}

export async function getDelegationStatus(
  account: PublicKey,
  rpcUrl = ROUTER_RPC_URL,
): Promise<DelegationStatus> {
  const res = await fetch(rpcUrl, {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    signal: AbortSignal.timeout(8_000),
    body: JSON.stringify({
      jsonrpc: "2.0",
      id: 1,
      method: "getDelegationStatus",
      params: [account.toBase58()],
    }),
  });
  if (!res.ok) {
    throw new Error(`getDelegationStatus HTTP ${res.status}`);
  }
  const json = (await res.json()) as { result?: DelegationStatus };
  return json.result ?? { isDelegated: false };
}

export async function fetchMarket(conn: Connection, market: PublicKey): Promise<MarketState> {
  const info = await conn.getAccountInfo(market, "confirmed");
  if (!info) throw new Error(`Market account ${market.toBase58()} not found`);
  return decodeMarket(info.data);
}
