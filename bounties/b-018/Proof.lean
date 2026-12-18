import LeanMultisig.Model.Proofs

open LeanMultisig.Model in
theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
      ms.threshold ≤ p.approved.length := by
  have validStart : p0.approved.Nodup ∧
      (∀ k ∈ p0.approved, ms.memberHasPermission k .vote = true) ∧
      (∀ time, p0.status ≠ .approved time) := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate
    simp
  have preserve : ∀ (q r : Proposal) (v : Bool × Pubkey × Int),
      q.approved.Nodup →
      (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) →
      (if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2) = .ok r →
      r.approved.Nodup ∧ (∀ k ∈ r.approved, ms.memberHasPermission k .vote = true) ∧
        (∀ time, r.status = .approved time → ms.threshold ≤ r.approved.length) := by
    intro q r v hnd hp hv
    rcases v with ⟨yes, who, now⟩
    cases yes
    · simp only [Bool.false_eq_true, ↓reduceIte] at hv
      unfold proposalReject at hv
      split at hv; · cases hv
      split at hv; · cases hv
      cases hq : q.status <;> simp only [hq] at hv
      all_goals try (cases hv)
      split at hv; · cases hv
      split at hv; · cases hv
      cases hv
      refine ⟨LeanMultisig.Model.Proofs.nodup_removeKey who _ hnd, ?_, ?_⟩
      · intro k hk
        exact hp k (LeanMultisig.Model.Proofs.mem_removeKey_imp who k _ hk)
      · intro time ht
        dsimp only at ht
        split at ht <;> simp_all
    · simp only [↓reduceIte] at hv
      have thresh := fun time => LeanMultisig.Model.Proofs.proposalApprove_approved_implies_threshold ms q r who now time hv
      unfold proposalApprove at hv
      split at hv; · cases hv
      split at hv; · cases hv
      rename_i hmember hperm
      cases hq : q.status <;> simp only [hq] at hv
      all_goals try (cases hv)
      split at hv; · cases hv
      split at hv; · cases hv
      rename_i hst hfresh
      cases hv
      have nf : who ∉ q.approved := by simpa using hfresh
      refine ⟨LeanMultisig.Model.Proofs.nodup_insertKeySorted_of_not_mem who _ hnd nf, ?_, thresh⟩
      intro k hk
      rcases (LeanMultisig.Model.Proofs.mem_insertKeySorted who k _).mp hk with he | he
      · subst k
        simpa using hperm
      · exact hp k he
  have walk : ∀ (vs : List (Bool × Pubkey × Int)) (q r : Proposal),
      q.approved.Nodup →
      (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) →
      (∀ time, q.status = .approved time → ms.threshold ≤ q.approved.length) →
      vs.foldlM (fun (x : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms x v.2.1 v.2.2 else proposalReject ms x v.2.1 v.2.2) q = .ok r →
      r.approved.Nodup ∧ (∀ k ∈ r.approved, ms.memberHasPermission k .vote = true) ∧
        (∀ time, r.status = .approved time → ms.threshold ≤ r.approved.length) := by
    intro vs
    induction vs with
    | nil =>
      intro q r hnd hp ht hr
      change Except.ok q = Except.ok r at hr
      cases hr
      exact ⟨hnd, hp, ht⟩
    | cons v vs ih =>
      intro q r hnd hp ht hr
      simp only [List.foldlM_cons] at hr
      generalize hstep : (if v.1 then proposalApprove ms q v.2.1 v.2.2 else
        proposalReject ms q v.2.1 v.2.2) = z at hr
      cases z with
      | error err => cases hr
      | ok next =>
        obtain ⟨hn, hpn, htn⟩ := preserve q next v hnd hp hstep
        exact ih next r hn hpn htn hr
  obtain ⟨hn, hp, ht⟩ := walk votes p0 p validStart.1 validStart.2.1
    (fun time he => False.elim (validStart.2.2 time he)) hrun
  exact ⟨hn, hp, ht ts happ⟩
