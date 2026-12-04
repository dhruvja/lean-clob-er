import { defineConfig, type Plugin } from "vite";
import fs from "fs";
import os from "os";
import path from "path";
import {
  Connection,
  Keypair,
  PublicKey,
  SystemProgram,
  Transaction,
  sendAndConfirmTransaction,
} from "@solana/web3.js";

const HOST = process.env.HOST ?? "127.0.0.1";
const PORT = Number(process.env.PORT ?? 3456);
const MAX_LOCAL_DRIPS = 20;
let localDrips = 0;

function localFundApiPlugin(): Plugin {
  return {
    name: "local-devnet-fund-api",
    configureServer(server) {
      server.middlewares.use("/api/fund", async (req, res) => {
        res.setHeader("Content-Type", "application/json");
        if (req.method !== "POST") {
          res.statusCode = 405;
          res.end(JSON.stringify({ ok: false, error: "Method not allowed" }));
          return;
        }
        const ct = req.headers["content-type"] ?? "";
        if (!ct.includes("application/json")) {
          res.statusCode = 415;
          res.end(JSON.stringify({ ok: false, error: "Content-Type must be application/json" }));
          return;
        }
        const origin = req.headers.origin;
        const host = req.headers.host;
        if (origin && host && !origin.endsWith(`://${host}`)) {
          res.statusCode = 403;
          res.end(JSON.stringify({ ok: false, error: "Cross-origin /api/fund request blocked" }));
          return;
        }
        if (localDrips >= MAX_LOCAL_DRIPS) {
          res.statusCode = 429;
          res.end(JSON.stringify({ ok: false, error: "Local devnet drip cap reached; restart server" }));
          return;
        }

        let raw = "";
        for await (const chunk of req) raw += chunk;
        try {
          const { pubkey } = JSON.parse(raw) as { pubkey?: string };
          if (!pubkey) throw new Error("Missing pubkey");
          const target = new PublicKey(pubkey);

          let secret: number[] | null = null;
          if (process.env.DEVNET_FUNDER_SECRET) {
            secret = JSON.parse(process.env.DEVNET_FUNDER_SECRET) as number[];
          } else if (process.env.DEVNET_FUNDER_KEYPAIR_PATH) {
            secret = JSON.parse(fs.readFileSync(process.env.DEVNET_FUNDER_KEYPAIR_PATH, "utf8")) as number[];
          } else if (process.env.ALLOW_LOCAL_ID_JSON === "1") {
            const kpPath = path.join(os.homedir(), ".config/solana/id.json");
            secret = JSON.parse(fs.readFileSync(kpPath, "utf8")) as number[];
          }

          if (secret) {
            const funder = Keypair.fromSecretKey(Uint8Array.from(secret));
            const conn = new Connection("https://rpc.magicblock.app/devnet", "confirmed");
            const tx = new Transaction().add(
              SystemProgram.transfer({
                fromPubkey: funder.publicKey,
                toPubkey: target,
                lamports: 50_000_000,
              }),
            );
            const sig = await sendAndConfirmTransaction(conn, tx, [funder]);
            localDrips += 1;
            res.end(JSON.stringify({ ok: true, sig, source: "local-funder" }));
          } else {
            const airdropConn = new Connection("https://api.devnet.solana.com", "confirmed");
            const sig = await airdropConn.requestAirdrop(target, 50_000_000);
            await airdropConn.confirmTransaction(sig, "confirmed");
            localDrips += 1;
            res.end(JSON.stringify({ ok: true, sig, source: "devnet-airdrop" }));
          }
        } catch (e) {
          res.statusCode = 500;
          res.end(JSON.stringify({ ok: false, error: (e as Error).message }));
        }
      });
    },
  };
}

export default defineConfig({
  plugins: [localFundApiPlugin()],
  define: {
    global: "globalThis",
  },
  resolve: {
    alias: {
      buffer: "buffer",
    },
  },
  optimizeDeps: {
    include: ["buffer", "@solana/web3.js"],
  },
  server: {
    host: HOST,
    port: PORT,
  },
  build: {
    outDir: "dist",
    target: "es2022",
  },
});
