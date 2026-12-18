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

private theorem compactWire {b r : Bytes} {n : Nat} (h : decCompact b = some (n,r)) :
    b = encCompact n ++ r := by
  cases b with
  | nil => contradiction
  | cons x xs =>
    by_cases hx : x < 128
    · simp [decCompact, hx] at h
      obtain ⟨rfl,rfl⟩ := h
      have hx' : x.toNat < 128 := hx
      simp [encCompact, hx']
    · have hx' : ¬ x.toNat < 128 := hx
      have bx := x.toNat_lt
      cases xs with
      | nil => simp [decCompact, hx] at h
      | cons y ys =>
        by_cases hy : y < 128
        · by_cases hyz : y = 0
          · simp [decCompact, hx, hyz] at h
          · simp [decCompact, hx, hy, hyz] at h
            obtain ⟨rfl,rfl⟩ := h
            have by' : y.toNat < 128 := hy
            have py : y.toNat ≠ 0 := fun eq => hyz (UInt8.toNat_inj.mp eq)
            have h0 : ¬ x.toNat - 128 + 128 * y.toNat < 128 := by omega
            have h1 : x.toNat - 128 + 128 * y.toNat < 16384 := by omega
            simp only [encCompact, ite_eq_right h0, ite_eq_left h1, List.cons_append, List.nil_append, List.cons.injEq]
            refine ⟨UInt8.toNat_inj.mp ?_, UInt8.toNat_inj.mp ?_, trivial⟩ <;>
              simp only [UInt8.toNat_ofNat'] <;> omega
        · have hy' : ¬ y.toNat < 128 := hy
          have by' := y.toNat_lt
          cases ys with
          | nil => simp [decCompact, hx, hy] at h
          | cons z zs =>
            by_cases hz : z = 0 ∨ z > 3
            · simp [decCompact, hx, hy, hz] at h
            · simp [decCompact, hx, hy, hz] at h
              obtain ⟨rfl,rfl⟩ := h
              have nz : z.toNat ≠ 0 := fun eq => hz (.inl (UInt8.toNat_inj.mp eq))
              have bz : ¬ (3 < z.toNat) := fun lt => hz (.inr lt)
              have h1 : ¬ x.toNat - 128 + 128 * (y.toNat - 128) + 16384 * z.toNat < 16384 := by omega
              have h0 : ¬ x.toNat - 128 + 128 * (y.toNat - 128) + 16384 * z.toNat < 128 := by omega
              simp only [encCompact, ite_eq_right h0, ite_eq_right h1, List.cons_append, List.nil_append, List.cons.injEq]
              refine ⟨UInt8.toNat_inj.mp ?_, UInt8.toNat_inj.mp ?_, UInt8.toNat_inj.mp ?_, trivial⟩ <;>
                simp only [UInt8.toNat_ofNat'] <;> omega

private def blockKeys : List Pubkey → Bytes
  | [] => []
  | k :: ks => k ++ blockKeys ks

private theorem keysWire {n : Nat} {b r : Bytes} {keys : List Pubkey}
    (h : readKeys n b = some (keys,r)) : keys.length = n ∧ b = blockKeys keys ++ r := by
  induction n generalizing b r keys with
  | zero => cases h; simp [blockKeys]
  | succ n ih =>
    obtain ⟨⟨k,r1⟩,hp,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨ks,r2⟩,hk,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨_,he⟩ := piece hp
    obtain ⟨hl,he'⟩ := ih hk
    simp [blockKeys, he, he', hl]

private def ixWire (i : CIx) : Bytes := encLE 1 i.progIdx ++
  (encCompact i.accts.length ++ (i.accts.map UInt8.ofNat ++ (encCompact i.data.length ++ i.data)))

private theorem partIx {b r : Bytes} {i : CIx} (h : readIx b = some (i,r)) :
    b = ixWire i ++ r := by
  obtain ⟨⟨p,r1⟩,h1,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨na,r2⟩,h2,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨ac,r3⟩,h3,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨nd,r4⟩,h4,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨d,r5⟩,h5,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨_,hw1⟩ := number h1
  have hw2 := compactWire h2
  obtain ⟨hl3,hw3⟩ := piece h3
  have hw4 := compactWire h4
  obtain ⟨hl5,hw5⟩ := piece h5
  simp [ixWire, hw1, hw2, hw3, hw4, hw5, hl3, hl5, Function.comp_def]

private def ixsWire : List CIx → Bytes
  | [] => []
  | i :: is => ixWire i ++ ixsWire is

private theorem partIxs {n : Nat} {b r : Bytes} {is : List CIx} (h : readIxs n b = some (is,r)) :
    is.length = n ∧ b = ixsWire is ++ r := by
  induction n generalizing b r is with
  | zero => cases h; simp [ixsWire]
  | succ n ih =>
    obtain ⟨⟨i,r1⟩,hp,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨is,r2⟩,hk,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have he := partIx hp
    obtain ⟨hl,he'⟩ := ih hk
    simp [ixsWire, he, he', hl]

private def bodyWire (h : Header) (ks : List Pubkey) (bh : Bytes) (is : List CIx) : Bytes :=
  encLE 1 h.numSig ++ (encLE 1 h.numROSigned ++ (encLE 1 h.numROUnsigned ++
    (encCompact ks.length ++ (blockKeys ks ++ (bh ++ (encCompact is.length ++ ixsWire is))))))

private theorem partBody {b r : Bytes} {hd : Header} {ks : List Pubkey} {bh : Bytes} {is : List CIx}
    (h : decodeBody b = some (hd,ks,bh,is,r)) : b = bodyWire hd ks bh is ++ r := by
  obtain ⟨⟨_,_⟩,h1,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_,_⟩,h2,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_,_⟩,h3,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_,_⟩,h4,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_,_⟩,h5,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_,_⟩,h6,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_,_⟩,h7,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_,_⟩,h8,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨_,e1⟩ := number h1
  obtain ⟨_,e2⟩ := number h2
  obtain ⟨_,e3⟩ := number h3
  have e4 := compactWire h4
  obtain ⟨l5,e5⟩ := keysWire h5
  obtain ⟨_,e6⟩ := piece h6
  have e7 := compactWire h7
  obtain ⟨l8,e8⟩ := partIxs h8
  simp [bodyWire,e1,e2,e3,e4,e5,e6,e7,e8,l5,l8]

private theorem okBind {α β : Type} {x : Except Reason α} {f : α → Except Reason β} {y : β}
    (h : x.bind f = .ok y) : ∃ z, x = .ok z ∧ f z = .ok y := by
  cases x with
  | error e => contradiction
  | ok z => exact ⟨z,rfl,h⟩

private theorem needOk {α : Type} {o : Option α} {v : α} (h : need o = .ok v) : o = some v := by
  cases o <;> simp_all [need]

private theorem tailWire {r : Bytes} (h : lookupsTail r = .ok ()) : r = [0] := by
  unfold lookupsTail at h
  split at h <;> try contradiction
  rename_i hp
  simpa [encCompact] using compactWire hp

private def messageWire (m : Msg) : Bytes :=
  (if m.versioned then [128] else []) ++ bodyWire m.header m.keys m.blockhash m.ixs ++
    (if m.versioned then [0] else [])

private theorem partMessage {b : Bytes} {m : Msg} (h : decodeMessage b = .ok m) :
    b = messageWire m := by
  cases b with
  | nil => contradiction
  | cons x xs =>
    by_cases hx : x < 128
    · simp only [decodeMessage, ite_eq_left hx, pure_bind] at h
      obtain ⟨⟨hd,ks,bh,is,tail⟩, hb, h⟩ := okBind h
      have e1 := partBody (needOk hb)
      by_cases ht : tail = []
      · subst tail
        cases h
        simpa [messageWire] using e1
      · simp [ht, bind, Except.bind] at h
    · by_cases hv : x = 128
      · simp only [decodeMessage, ite_eq_right hx, ite_eq_left hv, pure_bind] at h
        obtain ⟨⟨hd,ks,bh,is,tail⟩,hb,h⟩ := okBind h
        have e1 := partBody (needOk hb)
        obtain ⟨u, hu, he⟩ := okBind h
        cases u
        have ht : tail = [0] := tailWire hu
        cases he
        simp [messageWire, hv, e1, ht]
      · simp [decodeMessage, hx, hv, bind, Except.bind] at h
private theorem txnLayout {b : Bytes} {m : Msg} (h : decodeTx b = .ok m) :
    ∃ s : Bytes, s.length = 64*m.header.numSig ∧
      b = encCompact m.header.numSig ++ s ++ messageWire m := by
  obtain ⟨⟨n,r⟩,hn,h⟩ := okBind h
  obtain ⟨⟨s,body⟩,hs,h⟩ := okBind h
  obtain ⟨m',hm,h⟩ := okBind h
  by_cases he : n = m'.header.numSig
  · have same : m' = m := by simpa [he, bind, Except.bind, pure, Except.pure] using h
    subst m'
    obtain ⟨hl,hb⟩ := piece (needOk hs)
    have hw := compactWire (needOk hn)
    exact ⟨s, by simpa [he] using hl, by simp [hw, hb, he, partMessage hm]⟩
  · simp [he, bind, Except.bind] at h
end LeanGuard

open LeanGuard in
theorem LeanGuard.decodeTx_same_message (b b' : Bytes) (m : Msg)
    (h : decodeTx b = .ok m) (h' : decodeTx b' = .ok m) :
    ∃ sigs sigs' body : Bytes,
      sigs.length = 64 * m.header.numSig ∧ sigs'.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ body ∧
      b' = encCompact m.header.numSig ++ sigs' ++ body := by
  obtain ⟨s,hs,hb⟩ := txnLayout h
  obtain ⟨s',hs',hb'⟩ := txnLayout h'
  exact ⟨s,s',messageWire m,hs,hs',hb,hb'⟩

