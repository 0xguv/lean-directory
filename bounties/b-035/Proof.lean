import LeanGuard

namespace LeanGuard
private theorem piece {w : Nat} {b a r : Bytes} (h : takeN w b = some (a,r)) :
    a.length = w ∧ b = a ++ r := by
  unfold takeN at h
  split at h
  · rename_i hs
    cases h
    exact ⟨by simp [List.length_take, Nat.min_eq_left hs], (List.take_append_drop ..).symm⟩
  · contradiction

private theorem bytes_inverse (a : Bytes) : encLE a.length (decLE a) = a ∧ decLE a < 256 ^ a.length := by
  induction a with
  | nil => decide
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    have hr : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by omega
    have hq : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by omega
    simp only [List.length_cons, decLE, encLE, hr, hq, UInt8.ofNat_toNat, ih.1, Nat.pow_succ]
    constructor
    · trivial
    · have := ih.2; omega

private theorem number {w n : Nat} {b r : Bytes} (h : readLE w b = some (n,r)) :
    n < 256^w ∧ b = encLE w n ++ r := by
  unfold readLE at h
  obtain ⟨⟨a,s⟩, hp, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  obtain ⟨hl,hb⟩ := piece hp
  obtain ⟨hi, bound⟩ := bytes_inverse a
  simpa only [← hl, hi] using And.intro bound hb

private def keyBytes : Option Pubkey → Bytes
  | none => [0]
  | some k => 1 :: k

private theorem keyLayout {b r : Bytes} {k : Option Pubkey} (h : decodeOptKey b = some (k,r)) :
    (∀ key, k = some key → key.length = 32) ∧ b = keyBytes k ++ r := by
  unfold decodeOptKey at h
  split at h
  · cases h; simp [keyBytes]
  · obtain ⟨⟨ks,s⟩, hp, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    obtain ⟨hl,he⟩ := piece hp
    simp_all [keyBytes]
  · contradiction

private theorem finishOp {α : Type} {x y : α} {r : Bytes} (h : done x r = some y) :
    r = [] ∧ x = y := by
  unfold done at h
  split at h <;> simp_all

private theorem sysCanon {d : Bytes} {op : Op} (h : decodeSystem d = some op) :
  op.kind = .system ∧ op.WellFormed ∧ encodeOp op = d := by
  unfold decodeSystem at h
  split at h
  · obtain ⟨⟨a,r⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hr,ho⟩ := finishOp h
    obtain ⟨hb,he⟩ := number ha
    subst op
    simp_all [Op.kind, Op.WellFormed, encodeOp]
  · contradiction

private theorem tokCanon {d : Bytes} {op : Op} (h : decodeToken d = some op) :
  op.kind = .token ∧ op.WellFormed ∧ encodeOp op = d := by
  unfold decodeToken at h
  split at h
  · obtain ⟨⟨x0,r0⟩, p0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z0,e0⟩ := number p0
    obtain ⟨hr,ho⟩ := finishOp h
    subst op
    simp_all [Op.kind, Op.WellFormed, encodeOp]
  · obtain ⟨⟨x0,r0⟩, p0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z0,e0⟩ := number p0
    obtain ⟨⟨x1,r1⟩, p1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z1,e1⟩ := number p1
    obtain ⟨hr,ho⟩ := finishOp h
    subst op
    simp_all [Op.kind, Op.WellFormed, encodeOp]
  · obtain ⟨⟨x0,r0⟩, p0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z0,e0⟩ := number p0
    obtain ⟨hr,ho⟩ := finishOp h
    subst op
    simp_all [Op.kind, Op.WellFormed, encodeOp]
  · obtain ⟨⟨x0,r0⟩, p0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z0,e0⟩ := number p0
    obtain ⟨⟨x1,r1⟩, p1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z1,e1⟩ := number p1
    obtain ⟨hr,ho⟩ := finishOp h
    subst op
    simp_all [Op.kind, Op.WellFormed, encodeOp]
  · obtain ⟨⟨x0,r0⟩, p0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z0,e0⟩ := number p0
    obtain ⟨⟨x1,r1⟩, p1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z1,e1⟩ := keyLayout p1
    obtain ⟨hr,ho⟩ := finishOp h
    subst op
    cases x1 <;> simp_all [keyBytes, Op.kind, Op.WellFormed, encodeOp]
  · obtain ⟨hr,ho⟩ := finishOp h
    subst op
    simp_all [Op.kind, Op.WellFormed, encodeOp]
  · obtain ⟨⟨x0,r0⟩, p0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z0,e0⟩ := number p0
    obtain ⟨hr,ho⟩ := finishOp h
    subst op
    simp_all [Op.kind, Op.WellFormed, encodeOp]
  · obtain ⟨⟨x0,r0⟩, p0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z0,e0⟩ := number p0
    obtain ⟨⟨x1,r1⟩, p1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z1,e1⟩ := number p1
    obtain ⟨hr,ho⟩ := finishOp h
    subst op
    simp_all [Op.kind, Op.WellFormed, encodeOp]
  · contradiction

private theorem cuCanon {d : Bytes} {op : Op} (h : decodeComputeBudget d = some op) :
  op.kind = .computeBudget ∧ op.WellFormed ∧ encodeOp op = d := by
  unfold decodeComputeBudget at h
  split at h
  · obtain ⟨⟨x0,r0⟩, p0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z0,e0⟩ := number p0
    obtain ⟨hr,ho⟩ := finishOp h
    subst op
    simp_all [Op.kind, Op.WellFormed, encodeOp]
  · obtain ⟨⟨x0,r0⟩, p0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z0,e0⟩ := number p0
    obtain ⟨hr,ho⟩ := finishOp h
    subst op
    simp_all [Op.kind, Op.WellFormed, encodeOp]
  · contradiction

private theorem esCanon {d : Bytes} {op : EscOp} (h : decodeEsc d = some op) :
  (Op.esc op).WellFormed ∧ encodeOp (.esc op) = d := by
  unfold decodeEsc at h
  split at h
  · obtain ⟨⟨x0,r0⟩, p0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z0,e0⟩ := piece p0
    obtain ⟨hr,ho⟩ := finishOp h
    subst op
    simp_all [Op.WellFormed, encodeOp]
  · obtain ⟨⟨x0,r0⟩, p0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z0,e0⟩ := piece p0
    obtain ⟨hr,ho⟩ := finishOp h
    subst op
    simp_all [Op.WellFormed, encodeOp]
  · obtain ⟨⟨x0,r0⟩, p0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z0,e0⟩ := piece p0
    obtain ⟨⟨x1,r1⟩, p1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z1,e1⟩ := piece p1
    obtain ⟨⟨x2,r2⟩, p2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z2,e2⟩ := piece p2
    obtain ⟨⟨x3,r3⟩, p3, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z3,e3⟩ := number p3
    obtain ⟨⟨x4,r4⟩, p4, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z4,e4⟩ := piece p4
    obtain ⟨⟨x5,r5⟩, p5, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z5,e5⟩ := piece p5
    obtain ⟨hr,ho⟩ := finishOp h
    subst op
    simp_all [Op.WellFormed, encodeOp]
  · cases h; simp [Op.WellFormed, encodeOp]
  · cases h; simp [Op.WellFormed, encodeOp]
  · obtain ⟨⟨x0,r0⟩, p0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z0,e0⟩ := piece p0
    obtain ⟨hr,ho⟩ := finishOp h
    subst op
    simp_all [Op.WellFormed, encodeOp]
  · contradiction

private theorem ataCanon {d : Bytes} {op : Op} (h : decodeAta d = some op) :
    op.kind = .ata ∧ op.WellFormed ∧ encodeOp op = d := by
  unfold decodeAta at h
  split at h
  · cases h; exact ⟨rfl, trivial, rfl⟩
  · contradiction

end LeanGuard

open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k with
  | system => exact sysCanon h
  | token => exact tokCanon h
  | computeBudget => exact cuCanon h
  | escrow =>
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl, esCanon he⟩
  | ata => exact ataCanon h
  | memo => cases h; exact ⟨rfl, trivial, rfl⟩

