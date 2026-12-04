# `LeanSVM.Verify` API Cheatsheet

Complete symbol reference for `import LeanSVM.Verify` (`open LeanSVM LeanSVM.Verify`).
Every theorem is pure Lean 4 kernel (`[propext, Classical.choice, Quot.sound]` ONLY).

---

## 1. `LeanSVM.Verify.Memory`

| Symbol | Purpose |
|---|---|
| `Pubkey`, `Pubkey.zero` | Canonical 4 × `UInt64` pubkey (`DecidableEq`, `BEq`, `Repr`, `Inhabited`). |
| `systemProgId`, `splTokenProgId`, `splToken2022ProgId` | Canonical Solana System, SPL Token v1, and Token-2022 program IDs. |
| `SPL_TOKEN_SIZE` (`165`), `SPL_MINT_SIZE` (`82`), `SPL_TOKEN_{MINT,OWNER,AMOUNT,DELEGATE_OPT,DELEGATE,STATE,IS_NATIVE,DELEGATED_AMT,CLOSE_OPT,CLOSE_AUTH}_OFF` | Exact SPL Token v1 byte offsets. |
| `STACK_MEM_LO`, `STACK_MEM_HI` (`0x300000000`), `ACC_MEM_LO` (`0x400000000`) | Standard sBPF memory-region boundaries. |
| `readPubkey s p`, `writePubkey s p pk`, `accKey s acc`, `accOwner s acc` | 32-byte pubkey accessors. |
| `splBalance s tok`, `splMint s tok`, `splOwner s tok`, `splState s tok` | Real SPL Token v1 field accessors over `AccountView`. |
| `u64_add_toNat_noWrap`, `u64_sub_toNat_noWrap`, `u64_add_ge_self_iff` | Exact no-wrap `UInt64` arithmetic bridges. |
| `inSpan base len x`, `inSpanNat base len x`, `spansDisjoint b1 l1 b2 l2`, `memEqRange m1 m2 base len`, `memEqOutside m1 m2 R` | Byte-span predicates & frame algebra. |
| `mem_writeU{8,16,32}_outside`, `mem_writeU64_outside_span`, `mem_writePubkey_outside_span` | Raw byte preservation outside a written span. |
| `readU{8,16,32,64,Pubkey}_eq_of_memEqRange`, `readU64_writeU64_disjoint_span`, `readPubkey_writePubkey_same` | Kernel-clean read-over-write & range congruence lemmas. |

---

## 2. `LeanSVM.Verify.Pure`

| Symbol | Purpose |
|---|---|
| `PureM m` | `∀ s a s', m s = .ok a s' → s' = s`. |
| `PureM.{pure,fail,require,bind,seqRight,ite,dite,cond,natLoop}` | Structural closure combinators. |
| `PureM.{rawLoadU*,loadU*,checkedAdd64,checkedSub64,checkedMul64,pubkeyEq,requireSigner,requireWritable,requireNonDup,requireKeyEq,requireKeyNe,nextCursor,skipAccounts,parse0..8,parseStrict1..8,checkSystemProg,checkTokenProg,checkTokenOr2022Prog}` | Ready-made instances for every read-only `SolanaM` primitive & input parser. |

---

## 3. `LeanSVM.Verify.Specs`

| Symbol | Purpose |
|---|---|
| `LawfulMonad SolanaM`, `SolanaPS`, `WP SolanaM SolanaPS`, `WPMonad SolanaM SolanaPS` | `Std.Do` / `mvcgen` integration for `SolanaM`. |
| `triple_iff`, `triple_ok`, `triple_err`, `triple_succeeds` | Bridge between `⦃P⦄ m ⦃Q⦄` and `m s = .ok a s'` / `.err e s'`. |
| `{pure,fail,bind,require,rawLoadU*,loadU*,rawStoreU*,storeU*,checkedAdd64,checkedSub64,checkedMul64,pubkeyEq,pubkeyCopy,requireSigner,requireWritable,requireNonDup,requireKeyEq,requireKeyNe,addU64At,subU64At,stackAlloc,nextCursor}_ok_iff` | Bidirectional exact step lemmas (`↔`). |
| `mulDiv64_exists_ok_iff`, `mulDiv64Ceil_exists_ok_iff` | Exact iff-specs pairing `Math.mulDiv64*_ok_spec` and `Math.mulDiv64*_succeeds`. |
| `getClockSlot_ok_spec`, `getClockSlot_succeeds` | Clock sysvar safety + liveness + 40B stack frame. |
| `@[spec]` triples for `require`, `loadU*`, `storeU*`, `checked{Add,Sub,Mul}64`, `Math.mulDiv64`, `Math.mulDiv64Ceil`, `pubkeyEq`, `pubkeyCopy`, `require{Signer,Writable,NonDup,KeyEq,KeyNe}`, `addU64At`, `subU64At`, `stackAlloc`, `getClockSlot`, `AccountView.*` | Automatically picked up by `mvcgen`. |

---

## 4. `LeanSVM.Verify.Footprint`

| Symbol | Purpose |
|---|---|
| `WritesWithin R m`, `PreservesMeta m`, `PreservesStackSp m` | Write-footprint and metadata preservation predicates. |
| `WritesWithin.{weaken,of_pureM,of_pureM_any,pure,fail,require,bind,bind_union,seqRight,ite,dite,cond}` | Footprint composition combinators. |
| `WritesWithin.{frame,memEqRange_outside,readU8_outside,readU16_outside,readU32_outside,readU64_outside,readPubkey_outside,readU64_disjoint_span,readPubkey_disjoint_span}` | One-line frame preservation consequences. |
| `WritesWithin.{rawStoreU*,storeU*,addU64At,subU64At,pubkeyCopy,stackAlloc,setLamports,writeDataU*,zeroWords}` + `{mulDiv64,mulDiv64Ceil,getClockSlot}_stack_frame` | Primitive write footprints. |
| `StateAgreeOn R s1 s2`, `ReadsWithin R m`, `ReadsWithin.cross_market_noninterference` | Upward-monotone, `bind`-closed non-interference & cross-market isolation. |
| `forRange`, `forU64`, `forRange_invariant`, `forRange_triple`, `forRange_{pureM,writesWithin,readsWithin}`, `forU64_{invariant,writesWithin,readsWithin}`, `natCountdown_invariant` | Generic bounded-loop invariant rules (including `Std.Do` Hoare triple loop rule). |

---

## 5. `LeanSVM.Verify.Layout`

| Symbol | Purpose |
|---|---|
| `align8Mask_toNat`, `accStride_bounds` | Exact Solana 8-byte alignment & stride bounds (`88 + dataLen + 10240 + 8 ≤ stride`). |
| `SerializedAccSpec`, `ValidAccSlot`, `ValidSerializedInput`, `accPtr`, `afterAccsPtr`, `cursorAt` | Generic Solana sBPF v1 input-buffer specification for arbitrary `accs : List SerializedAccSpec`. |
| `ValidSerializedInput.{accPtr_toNat,nextCursor_at,cursorAt_valid,skipAccounts_valid,slots_disjoint,data_disjoint,slot_above_stack,parse1_valid..parse8_valid,requireNonDup_at}` | Exact pointers (up to 8 accounts), pairwise disjoint `[dataPtr, +dataLen+10240)` spans, zero wrap, non-dup check, and stack separation (`≥ ACC_MEM_LO > STACK_MEM_HI`). |
| `FieldSpan`, `FieldSpan.disjoint`, `FieldSpan.disjoint_sound`, `StructLayout.pairwiseDisjoint`, `StructLayout.pairwiseDisjoint_sound` | Declarative struct-field layout disjointness checked by `decide`. |
| `read{U64,U8,Pubkey}_write{U64,U8,Pubkey}_field_disj` | One-liner read-over-write preservation for distinct struct fields. |

---

## 6. `LeanSVM.Verify.Cpi`

| Symbol | Purpose |
|---|---|
| `memReadU64_eq_readU64`, `memWriteU64_eq_writeU64_mem`, `memWriteU64_outside`, `memReadU64_writeU64_{same,disjoint}`, `memEq32_iff_readPubkey`, `memIsZero32_iff_readPubkey`, `memZeroBytes_{outside,inside}`, `memCopyBytes_outside` | Clean bridges between `Runtime.lean` raw byte maps and `SvmState`. |
| `sysInvokeSignedC_preserves_caller_meta`, `sysInvokeSignedC_preserves_caller_frame`, `sysInvokeSignedC_preserves_foreign_account_data` | Universal Agave CPI isolation (quantified over ALL `cpiHandler`s): caller stack/metadata preserved, foreign-owned `data`/`data_len`/`owner` untouchable, foreign `lamports` non-decreasing. |
| `defaultCpiHandler_splTransferChecked_ok`, `defaultCpiHandler_splTransferChecked_succeeds` | General safety + liveness + exact balance transition & byte frame for SPL Token v1 `TransferChecked` (op 12). |
| `defaultCpiHandler_splInitializeAccount3_ok`, `defaultCpiHandler_splInitializeAccount3_succeeds` | General safety + liveness + dirty-buffer zeroing (`+72..165`) + exact mint/owner/state=1/amount=0 & byte frame for SPL Token v1 `InitializeAccount3` (op 18). |
| `defaultCpiHandler_systemTransfer_ok`, `defaultCpiHandler_systemTransfer_succeeds` | General safety + liveness + lamport conservation & frame for `SystemProgram::Transfer` (op 2). |
| `defaultCpiHandler_systemAllocate_ok`, `defaultCpiHandler_systemAssign_ok` | General safety + zeroing / owner-update frame for `SystemProgram::Allocate` & `Assign`. |
| `pdaDerive`, `pda3SeedsBytes`, `not_global_pda_injective` | Canonical SHA-256 PDA derivation + pigeonhole refutation proving global injectivity over `List UInt8` is false! |
| `pdaListDistinct`, `PdaListDistinct`, `pdaListDistinct_sound` | Decidable finite concrete PDA pairwise distinctness (`by decide`/`rfl`, ZERO crypto assumption!). |
| `PdaTargetSeedUnique`, `pda3_target_seed_unique` | Satisfiable fixed-target second-preimage uniqueness for ONE concrete deployed PDA (`seeds.length ≤ 512`, NOT refutable by pigeonhole; prefer `IsOffCurvePda` / `PdaListDistinct` wherever they suffice). |
| `IsOffCurvePda`, `UserSignersOnCurve`, `offCurve_ne_onCurve`, `offCurve_not_in_signers` | Ed25519 off-curve PDA vs on-curve user-signer separation (`pda ≠ user`, `pda ∉ signers`, ZERO hash assumption!). |

---

## 7. `LeanSVM.Verify.World`

| Symbol | Purpose |
|---|---|
| `executeTxn`, `executeTxn_preserves` | Atomic `SvmState` transaction wrapper (commit on `.ok ()`, full revert on `.err _`). |
| `dispatchTag`, `dispatchTag_preserves_of_handlers`, `parseAndDispatch_preserves` | Generic opcode-dispatch invariant preservation (handles unknown opcodes automatically). |
| `ChainAcct` (`splMint`, `splOwner`, `splAmount`, `splDelegateOpt`, `splDelegate`, `splState`, `isInitSplTokenV1`), `Chain`, `TxAccMeta` | Persistent account-database Solana state (no signer flags stored persistently). |
| `serializeTx`, `serializeTx_valid_input`, `serializeTx_isSigner_iff`, `serializeTx_resets_runtime`, `serializeTx_data_byte`, `serializeTx_ix_byte` | Per-tx serializer producing a fresh `SvmState` (resets `stackSp`, `txDataAllocated`, `cpiHandler`), PROVING `ValidSerializedInput` AND unforgeable `isSigner ≠ 0 ↔ key ∈ signers`! |
| `commitTx`, `commitTx_readOnly_eq`, `commitTx_single_writable`, `byteArrayReadU64_readByteArray`, `executeChainTxn`, `executeChainTxn_preserves` | Writes back ALL writable accounts in `metas` from `sPost` (propagating both program-owned state and CPI-mutated SPL/System accounts) and atomically reverts on `.err`. |
| `ExternalCannotSign`, `ChainStep` (`targetTx`, `tick`, `externalTx`), `ChainTrace`, `chainTrace_preserves`, `chainTrace_monotonic`, `externalTx_pda_vault_non_debit`, `chainTrace_real_handler_witness` | Account-database multi-tx trace model with unforgeable top-level on-curve signers, non-decreasing lamport credits to `progId`-owned accounts, derived PDA vault non-debit, arbitrary external mutations/donations/slot jumps, and a real `SolanaM` handler non-vacuity witness! |
| `VaultTransfer`, `netTransferDelta`, `VaultLedgerTrace`, `splBalance_preserved_of_writesWithin`, `vaultLedger_of_splTransferChecked_credit`, `vaultLedger_of_splTransferChecked_debit`, `vault_delta_eq_signed_transfers`, `vault_delta_single_credit`, `vault_delta_single_debit` | Generic token-ledger conservation + direct CPI → `VaultLedgerTrace` bridges: `Δ(splBalance vaultTok) = netTransferDelta transfers`. |
