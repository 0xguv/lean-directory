import FoundraSpendQuota
set_option linter.unusedSimpArgs false
open LeanSVM LeanSVM.Verify Foundra.SpendQuota
namespace B013Frame

private def post {α : Type} : SvmStep α → SvmState
  | .ok _ s => s
  | .err _ s => s

private def keeps (x : UInt64) {α : Type} (m : SolanaM α) := ∀ s, (post (m s)).mem x = s.mem x

private theorem keepBind {x : UInt64} {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : keeps x m) (hf : ∀ a, keeps x (f a)) : keeps x (m >>= f) := by
  intro s
  have h := hm s
  change (post (SolanaM.bind m f s)).mem x = s.mem x
  unfold SolanaM.bind
  cases e : m s with
  | err c t => simpa only [e,post] using h
  | ok a t => exact (hf a t).trans (by simpa only [e,post] using h)

private theorem keepReq (x : UInt64) (b : Bool) (c : UInt64) : keeps x (SolanaM.require b c) := by
  cases b <;> intro s <;> rfl

private theorem keepKey (x a b err : UInt64) : keeps x (requireKeyEq a b err) := by
  unfold requireKeyEq
  apply keepBind _ (fun _ => keepReq _ _ _)
  intro s
  have h := (pubkeyEq_ok_iff a b (decide (readPubkey s a = readPubkey s b)) s s).mpr ⟨rfl,rfl⟩
  rw [h]; rfl

private theorem keepReserve (x b c r e n a : UInt64) : keeps x (reserve b c r e n a) := by
  intro s
  unfold reserve
  repeat' first | split | rfl

private theorem storeSlot {x base : UInt64} (off val : UInt64)
    (fits : base.toNat + 72 ≤ 2^64) (bound : off.toNat + 8 ≤ 72)
    (out : x.toNat < base.toNat ∨ base.toNat + 72 ≤ x.toNat) :
    keeps x (rawStoreU64 (base + off) val) := by
  intro s
  have exactAddr : (base + off).toNat = base.toNat + off.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  apply mem_writeU64_outside_span
  · rw [exactAddr]; omega
  · simp [inSpan, exactAddr]; omega

private theorem copySlot {x base : UInt64} (src : UInt64)
    (fits : base.toNat + 72 ≤ 2^64)
    (out : x.toNat < base.toNat ∨ base.toNat + 72 ≤ x.toNat) :
    keeps x (pubkeyCopy (base + 8) src) := by
  unfold pubkeyCopy
  refine keepBind (by intro s; rfl) (fun v0 => ?_)
  refine keepBind (storeSlot 8 v0 fits (by decide) out) (fun _ => ?_)
  refine keepBind (by intro s; rfl) (fun v1 => ?_)
  refine keepBind (by simpa only [UInt64.add_assoc] using storeSlot (8+8 : UInt64) _ fits (by decide) out) (fun _ => ?_)
  refine keepBind (by intro s; rfl) (fun v2 => ?_)
  refine keepBind (by simpa only [UInt64.add_assoc] using storeSlot (8+16 : UInt64) _ fits (by decide) out) (fun _ => ?_)
  refine keepBind (by intro s; rfl) (fun v3 => ?_)
  simpa only [UInt64.add_assoc] using storeSlot (8+24 : UInt64) v3 fits (by decide) out

private def tail (quota authority : AccountView) (ix : ByteSlice) (pid : Ptr) : SolanaM Unit := do
  SolanaM.require (ix.len == 24) Err.invalidInstructionData
  AccountView.requireNonDup quota
  AccountView.requireNonDup authority
  AccountView.requireWritable quota
  AccountView.requireSigner authority
  requireKeyEq (AccountView.ownerPtr quota) pid Err.illegalOwner
  let size ← AccountView.dataLen quota
  SolanaM.require (size == quotaSize) Err.invalidAccountData
  let operation ← loadU64 ix.ptr 0
  let first ← loadU64 ix.ptr 8
  let second ← loadU64 ix.ptr 16
  if operation == 1 then initializeQuota quota authority first second
  else if operation == 2 then reserveQuota quota authority first second
  else SolanaM.fail Err.invalidInstructionData

private theorem tailFrame (q a : AccountView) (ix : ByteSlice) (pid x : Ptr)
    (fits : (AccountView.dataPtr q).toNat + 72 ≤ 2 ^ 64)
    (out : x.toNat < (AccountView.dataPtr q).toNat ∨ (AccountView.dataPtr q).toNat + 72 ≤ x.toNat) :
    keeps x (tail q a ix pid) := by
  have slot (o v : UInt64) (ho : o.toNat + 8 ≤ 72) : keeps x (AccountView.writeDataU64 q o v) := by
    simpa only [AccountView.writeDataU64, AccountView.dataPtr, UInt64.add_assoc] using
      storeSlot o v fits ho out
  have signer (p : AccountView) : keeps x (AccountView.requireSigner p) := by
    unfold AccountView.requireSigner AccountView.isSigner
    exact keepBind (keepBind (by intro s; rfl) (fun _ => by intro s; rfl)) (fun _ => keepReq _ _ _)
  have writable (p : AccountView) : keeps x (AccountView.requireWritable p) := by
    unfold AccountView.requireWritable AccountView.isWritable
    exact keepBind (keepBind (by intro s; rfl) (fun _ => by intro s; rfl)) (fun _ => keepReq _ _ _)
  have nondup (p : AccountView) : keeps x (AccountView.requireNonDup p) := by
    exact keepBind (by intro s; rfl) (fun _ => keepReq _ _ _)
  have init (u v : UInt64) : keeps x (initializeQuota q a u v) := by
    unfold initializeQuota
    refine keepBind (signer q) (fun _ => ?_)
    refine keepBind (by intro s; rfl) (fun version => ?_)
    refine keepBind (keepReq _ _ _) (fun _ => ?_)
    refine keepBind (keepReq _ _ _) (fun _ => ?_)
    refine keepBind (copySlot _ fits out) (fun _ => ?_)
    refine keepBind (slot 40 _ (by decide)) (fun _ => ?_)
    refine keepBind (slot 48 _ (by decide)) (fun _ => ?_)
    refine keepBind (slot 56 _ (by decide)) (fun _ => ?_)
    refine keepBind (slot 64 _ (by decide)) (fun _ => ?_)
    exact slot 0 1 (by decide)
  have res (u v : UInt64) : keeps x (reserveQuota q a u v) := by
    unfold reserveQuota
    refine keepBind (by intro s; rfl) (fun _ => ?_)
    refine keepBind (keepReq _ _ _) (fun _ => ?_)
    refine keepBind (keepKey _ _ _ _) (fun _ => ?_)
    refine keepBind (by intro s; rfl) (fun budget => ?_)
    refine keepBind (by intro s; rfl) (fun cap => ?_)
    refine keepBind (by intro s; rfl) (fun old => ?_)
    refine keepBind (by intro s; rfl) (fun seq => ?_)
    apply keepBind (keepReserve _ _ _ _ _ _ _)
    rintro ⟨t,n⟩
    refine keepBind (slot 56 t (by decide)) (fun _ => ?_)
    exact slot 64 n (by decide)
  unfold tail
  refine keepBind (keepReq _ _ _) (fun _ => ?_)
  refine keepBind (nondup q) (fun _ => ?_)
  refine keepBind (nondup a) (fun _ => ?_)
  refine keepBind (writable q) (fun _ => ?_)
  refine keepBind (signer a) (fun _ => ?_)
  refine keepBind (keepKey _ _ _ _) (fun _ => ?_)
  refine keepBind (by intro s; rfl) (fun _ => ?_)
  refine keepBind (keepReq _ _ _) (fun _ => ?_)
  refine keepBind (by intro s; rfl) (fun op => ?_)
  refine keepBind (by intro s; rfl) (fun first => ?_)
  refine keepBind (by intro s; rfl) (fun second => ?_)
  split
  · exact init _ _
  split
  · exact res _ _
  · intro s; rfl

private theorem nextExists (p : Ptr) (s : SvmState) : ∃ a, AccountView.nextCursor p s = .ok a s := by
  unfold AccountView.nextCursor
  simp only [rawLoadU8, rawLoadU64, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure]
  split <;> exact ⟨_,rfl⟩

end B013Frame

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  by_cases count : state.readU64 input = 2
  · obtain ⟨a, e1⟩ := B013Frame.nextExists (Input.firstAccount input) state
    obtain ⟨b, e2⟩ := B013Frame.nextExists a state
    let ix : ByteSlice := ⟨b + 8, state.readU64 b⟩
    let pid := b + 8 + state.readU64 b
    have parse : Input.parse2 input state = .ok (Input.firstAccount input, a, ix, pid) state := by
      simp [Input.parse2, Input.numAccounts, rawLoadU64, Bind.bind, SolanaM.bind, count,
        SolanaM.require, SolanaM.pure, e1, e2, Input.skipAccounts, Pure.pure, ix, pid]
    have step : entrypoint input state = B013Frame.tail (Input.firstAccount input) a ix pid state := by
      unfold entrypoint
      simp only [Input.numAccounts, rawLoadU64, Bind.bind, SolanaM.bind, count, beq_self_eq_true,
        SolanaM.require, SolanaM.pure, ite_true, parse]
      rfl
    have fr := B013Frame.tailFrame (Input.firstAccount input) a ix pid addr fits outside state
    unfold SolanaM.runEntry at accepted
    rw [step] at accepted
    cases eq : B013Frame.tail (Input.firstAccount input) a ix pid state with
    | ok u t =>
      cases u
      rw [eq] at accepted fr
      have hr : t = result := congrArg Prod.snd accepted
      exact hr ▸ fr
    | err c t =>
      rw [eq] at accepted fr
      have hr : t = result := congrArg Prod.snd accepted
      exact hr ▸ fr
  · simp [entrypoint, SolanaM.runEntry, Input.numAccounts, rawLoadU64, Bind.bind, SolanaM.bind,
      count, SolanaM.require, SolanaM.fail, Err.invalidArgument] at accepted

