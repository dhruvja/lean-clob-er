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

function localFundApiPlugin(): Plugin {
  return {
    name: "local-devnet-fund-api",
    configureServer(server) {
      server.middlewares.use("/api/fund", async (req, res) => {
        if (req.method !== "POST") {
          res.statusCode = 405;
          res.end(JSON.stringify({ ok: false, error: "Method not allowed" }));
          return;
        }
        let raw = "";
        for await (const chunk of req) raw += chunk;
        try {
          const { pubkey } = JSON.parse(raw) as { pubkey?: string };
          if (!pubkey) throw new Error("Missing pubkey");
          const target = new PublicKey(pubkey);
          const kpPath = path.join(os.homedir(), ".config/solana/id.json");
          const secret = process.env.DEVNET_FUNDER_SECRET
            ? (JSON.parse(process.env.DEVNET_FUNDER_SECRET) as number[])
            : (JSON.parse(fs.readFileSync(kpPath, "utf8")) as number[]);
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
          res.setHeader("Content-Type", "application/json");
          res.end(JSON.stringify({ ok: true, sig, source: "local-funder" }));
        } catch (e) {
          res.statusCode = 500;
          res.setHeader("Content-Type", "application/json");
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
    host: "0.0.0.0",
    port: 3456,
  },
  build: {
    outDir: "dist",
    target: "es2022",
  },
});
