import LeanBunker.Action

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DoStep LeanBunker LeanBunker.Action

private theorem readByteThen {α : Type} (p off : UInt64) (f : UInt8 → SolanaM α) (s : SvmState) :
    (loadU8 p off >>= f) s = f (s.readU8 (p + off)) s := rfl

private theorem readWordThen {α : Type} (p off : UInt64) (f : UInt64 → SolanaM α) (s : SvmState) :
    (loadU64 p off >>= f) s = f (s.readU64 (p + off)) s := rfl

/-- A successful optional field leaves memory untouched, records the byte flag faithfully,
    and advances over exactly that flag and the optional payload. -/
private theorem fieldLayout {p len off size x next : UInt64} {present : Bool} {s t : SvmState}
    (h : takeOpt p len off size s = .ok (present, x, next) t) :
    t = s ∧ s.readU8 (p + off) = (if present then 1 else 0) ∧
      next = off + 1 + (if present then size else 0) := by
  rw [takeOpt, do_require_bind_ok] at h
  obtain ⟨_, h⟩ := h
  rw [readByteThen] at h
  split at h
  · obtain ⟨hp, hs⟩ := (pure_ok_iff ..).mp h
    cases hp
    simp_all
  · rw [do_require_bind_ok] at h
    obtain ⟨guard, h⟩ := h
    obtain ⟨hp, hs⟩ := (pure_ok_iff ..).mp h
    cases hp
    simp_all

open LeanSVM in
theorem LeanBunker.Action.decode_ok_exact_layout (p len : UInt64) (s s' : SvmState)
    (a : LeanBunker.ActionView) (h : LeanBunker.Action.decode p len s = .ok a s') :
    (a.tag = 0 ∧ len = 73) ∨ (a.tag = 1 ∧ len = 65) ∨
    (a.tag = 2 ∧
      s.readU8 (p + 33) = (if a.hasUnixTs then 1 else 0) ∧
      s.readU8 (p + 34 + (if a.hasUnixTs then 8 else 0)) = (if a.hasEpoch then 1 else 0) ∧
      s.readU8 (p + 35 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0)) =
        (if a.hasCustodian then 1 else 0) ∧
      len = 36 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0) +
        (if a.hasCustodian then 32 else 0)) ∨
    (a.tag = 3 ∧ len = 899) ∨ (a.tag = 4 ∧ len = 2) := by
  rw [decode, do_require_bind_ok] at h
  obtain ⟨_, h⟩ := h
  rw [readByteThen] at h
  split at h
  · left
    rw [do_require_bind_ok] at h
    obtain ⟨hl, h⟩ := h
    rw [readWordThen] at h
    obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp h
    simp_all [TAG_WITHDRAW, WITHDRAW_LEN]
  split at h
  · right; left
    rw [do_require_bind_ok] at h
    obtain ⟨hl, h⟩ := h
    obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp h
    simp_all [TAG_AUTHORIZE_WITHDRAWER, AUTHORIZE_WITHDRAWER_LEN]
  split at h
  · right; right; left
    obtain ⟨⟨u, ux, n₁⟩, t₁, hu, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨rfl, fu, rfl⟩ := fieldLayout hu
    obtain ⟨⟨e, ex, n₂⟩, t₂, he, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨rfl, fe, rfl⟩ := fieldLayout he
    obtain ⟨⟨c, cx, n₃⟩, t₃, hc, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨rfl, fc, rfl⟩ := fieldLayout hc
    rw [do_require_bind_ok] at h
    obtain ⟨hl, h⟩ := h
    cases u <;> cases e <;> cases c
    all_goals
      change SvmStep.ok _ _ = SvmStep.ok a s' at h
      cases h
      simp_all [TAG_SET_LOCKUP, UInt64.add_assoc]
  split at h
  · right; right; right; left
    rw [do_require_bind_ok] at h
    obtain ⟨hl, h⟩ := h
    rw [readByteThen] at h
    obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp h
    simp_all [TAG_REPLACE_KEY, REPLACE_KEY_LEN, RAW_PUBKEY_LEN]
  split at h
  · right; right; right; right
    rw [do_require_bind_ok] at h
    obtain ⟨hl, h⟩ := h
    rw [readByteThen] at h
    obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp h
    simp_all [TAG_SET_THRESHOLD, SET_THRESHOLD_LEN]
  · exact False.elim ((fail_ok_iff ..).mp h)