import FoundraSpendQuota

open LeanSVM LeanSVM.Verify

private theorem b012_guard (q : Bool) (code : UInt64) (k : Unit → SolanaM Unit)
    (s t : SvmState) (hn : code ≠ 0) :
    SolanaM.runEntry (SolanaM.require q code >>= k) s = (0, t) ↔
      q = true ∧ SolanaM.runEntry (k ()) s = (0, t) := by
  cases q
  · change (code, s) = (0, t) ↔ _
    simp [hn]
  · change SolanaM.runEntry (k ()) s = (0, t) ↔ _
    simp

private theorem b012_key_as_guard (a b : Ptr) (code : UInt64) (s : SvmState) :
    requireKeyEq a b code s = SolanaM.require (decide (readPubkey s a = readPubkey s b)) code s := by
  have h := (pubkeyEq_ok_iff a b (decide (readPubkey s a = readPubkey s b)) s s).2 ⟨rfl, rfl⟩
  unfold requireKeyEq
  simp [Bind.bind, SolanaM.bind, h]

private theorem b012_key_then (a b : Ptr) (code : UInt64) (k : Unit → SolanaM Unit)
    (s t : SvmState) (hn : code ≠ 0) :
    SolanaM.runEntry (requireKeyEq a b code >>= k) s = (0, t) ↔
      readPubkey s a = readPubkey s b ∧ SolanaM.runEntry (k ()) s = (0, t) := by
  have eqRun : (requireKeyEq a b code >>= k) s =
      (SolanaM.require (decide (readPubkey s a = readPubkey s b)) code >>= k) s := by
    simp only [Bind.bind, SolanaM.bind, b012_key_as_guard]
  unfold SolanaM.runEntry
  rw [eqRun]
  simpa [SolanaM.runEntry] using
    (b012_guard (decide (readPubkey s a = readPubkey s b)) code k s t hn)

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  unfold entrypoint at accepted
  change SolanaM.runEntry (SolanaM.require (state.readU64 input == 2) Err.invalidArgument >>= _) state =
  (0, result) at accepted
  obtain ⟨hc, accepted⟩ := (b012_guard _ _ _ _ _ (by decide)).1 accepted
  have hc : state.readU64 input = 2 := beq_iff_eq.mp hc
  have hp (q : AccountView) :
    AccountView.nextCursor q state =
      .ok (if state.readU8 q = ABI.nonDupMarker then
        q + ((state.readU64 (q + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&& ABI.align8Mask)
        else q + 8) state := by
    simp [AccountView.nextCursor, Bind.bind, SolanaM.bind, rawLoadU8,
      Pure.pure] <;> split <;> rfl
  let after := if state.readU8 authority = ABI.nonDupMarker then
        authority + ((state.readU64 (authority + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&& ABI.align8Mask)
        else authority + 8
  let ix : ByteSlice := ⟨after + 8, state.readU64 after⟩
  have hparse : Input.parse2 input state =
      .ok (Input.firstAccount input, authority, ix, ix.ptr + ix.len) state := by
    simp [Input.parse2, Input.numAccounts, rawLoadU64, Bind.bind, SolanaM.bind,
      SolanaM.require, Pure.pure, SolanaM.pure, hc, second, hp, Input.skipAccounts, ix, after]
  have heq {m : SolanaM (AccountView × AccountView × ByteSlice × Ptr)}
      {f : (AccountView × AccountView × ByteSlice × Ptr) → SolanaM Unit}
      (hh : m state = .ok (Input.firstAccount input, authority, ix, ix.ptr + ix.len) state) :
      SolanaM.runEntry (m >>= f) state =
        SolanaM.runEntry (f (Input.firstAccount input, authority, ix, ix.ptr + ix.len)) state := by
    simp [SolanaM.runEntry, Bind.bind, SolanaM.bind, hh]
  rw [heq hparse] at accepted
  obtain ⟨_, accepted⟩ := (b012_guard _ _ _ _ _ (by decide)).1 accepted
  change SolanaM.runEntry (SolanaM.require (state.readU8 (Input.firstAccount input) == ABI.nonDupMarker)
    Err.invalidAccountData >>= _) state = (0, result) at accepted
  obtain ⟨_, accepted⟩ := (b012_guard _ _ _ _ _ (by decide)).1 accepted
  change SolanaM.runEntry (SolanaM.require (state.readU8 authority == ABI.nonDupMarker)
    Err.invalidAccountData >>= _) state = (0, result) at accepted
  obtain ⟨_, accepted⟩ := (b012_guard _ _ _ _ _ (by decide)).1 accepted
  change SolanaM.runEntry (SolanaM.require (state.readU8 (Input.firstAccount input + ABI.accIsWritableOffset) != 0)
    Err.invalidAccountData >>= _) state = (0, result) at accepted
  obtain ⟨_, accepted⟩ := (b012_guard _ _ _ _ _ (by decide)).1 accepted
  change SolanaM.runEntry (SolanaM.require (state.readU8 (authority + ABI.accIsSignerOffset) != 0)
    Err.missingRequiredSignature >>= _) state = (0, result) at accepted
  obtain ⟨sig, accepted⟩ := (b012_guard _ _ _ _ _ (by decide)).1 accepted
  obtain ⟨_, accepted⟩ := (b012_key_then _ _ _ _ _ _ (by decide)).1 accepted
  change SolanaM.runEntry (SolanaM.require
    (state.readU64 (Input.firstAccount input + ABI.accDataLenOffset) == quotaSize)
    Err.invalidAccountData >>= _) state = (0, result) at accepted
  obtain ⟨_, accepted⟩ := (b012_guard _ _ _ _ _ (by decide)).1 accepted
  refine ⟨bne_iff_ne.mp sig, ?_⟩
  change SolanaM.runEntry (if state.readU64 (ix.ptr + 0) == 1 then
    initializeQuota (Input.firstAccount input) authority (state.readU64 (ix.ptr + 8)) (state.readU64 (ix.ptr + 16))
    else if state.readU64 (ix.ptr + 0) == 2 then
      reserveQuota (Input.firstAccount input) authority (state.readU64 (ix.ptr + 8)) (state.readU64 (ix.ptr + 16))
    else SolanaM.fail Err.invalidInstructionData) state = (0, result) at accepted
  split at accepted
  · unfold initializeQuota at accepted
    change SolanaM.runEntry (SolanaM.require (state.readU8 (Input.firstAccount input + ABI.accIsSignerOffset) != 0)
      Err.missingRequiredSignature >>= _) state = (0, result) at accepted
    obtain ⟨_, accepted⟩ := (b012_guard _ _ _ _ _ (by decide)).1 accepted
    change SolanaM.runEntry (SolanaM.require
      (state.readU64 (Input.firstAccount input + (ABI.accDataOffset + 0)) == 0)
      Err.accountAlreadyInitialized >>= _) state = (0, result) at accepted
    have hi := ((b012_guard _ _ _ _ _ (by decide)).1 accepted).1
    have hz : state.readU64 (Input.firstAccount input + (ABI.accDataOffset + 0)) = 0 := beq_iff_eq.mp hi
    have : state.readU64 (Input.firstAccount input + (ABI.accDataOffset + 0)) = 1 := initialized
    exact False.elim ((by decide : (0 : UInt64) ≠ 1) (hz.symm.trans this))
  · split at accepted
    · unfold reserveQuota at accepted
      change SolanaM.runEntry (SolanaM.require
        (state.readU64 (Input.firstAccount input + (ABI.accDataOffset + 0)) == 1)
        Err.uninitializedAccount >>= _) state = (0, result) at accepted
      obtain ⟨_, accepted⟩ := (b012_guard _ _ _ _ _ (by decide)).1 accepted
      exact ((b012_key_then _ _ _ _ _ _ (by decide)).1 accepted).1
    · simp [SolanaM.runEntry, SolanaM.fail, Err.invalidInstructionData] at accepted
