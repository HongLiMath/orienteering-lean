import Orienteering.LeafRate

namespace Orienteering.Growth.Param

open DP Prune Prune.Path Classical
noncomputable section
variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {s : State V} {A : V → Bool} {lam : Rat} {fs : List (Frame V)}
  {M S F : Region V} {x y v : V} {xs ys : List V} {es : Pairs V}
  {rows : V → List (Atom V)}

/-- Integrating the charged degree inequality at a deletion pays for
the next leaf. The price of the chain is left visible for the payment
lemma. At this stage the reference and selected tree may differ. -/
theorem integrated_chain {E G : Prune.Graph V}
    (h : History I A lam fs s) (l : Ledger I A lam fs s rows)
    (p : Point T E G M F S v)
    (kept : ∀ e ∈ es, F e.1 ∧ F e.2)
    (valid : ∀ z ∈ fs,
      Partition T G F (groups z.before F true) (groups z.before F false) (crossing z.before es) ∧
      ∀ D ∈ groups z.before F true ++ groups z.before F false, Connected E M D) :
    prices fs (fun D => count D es) + 2 * chainPrice I rows S v ≤ 2 * priceOn I rows F := by
  rw [← price_chain l,← l.met_eq]
  have rate (z : Frame V) (m : z ∈ fs) :
      period z.before z.move.1 (fun D => count D es) +
      2 * period z.before z.move.1 (onChain S v) ≤ 2 * period z.before z.move.1 (met F) := by
    have a := h.snapshot m
    rw [degree_rate _ _ F _ kept,chain_rate a.sound _ p.live,met_rate]
    have b := p.degree (valid z m).1 (valid z m).2
    have r := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr b) a.delay
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.add_mul,Rat.mul_assoc] at r
    exact r
  clear valid h l
  unfold prices
  induction fs with
  | nil => simp [total]; grind
  | cons z zs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp rate
    have := ih b
    simp only [total]
    grind

theorem charge_same (h : History I A lam fs s) (l : Ledger I A lam fs s rows)
    (fixed : A x = true)
    (trace : Blocks h.hierarchy (graph fs) full M)
    (conn : Connected (graph fs) (members xs) full) (root : x ∈ xs)
    (p : Point h.hierarchy (graph fs) (graph fs) M (members xs) S v) :
    cost I (surviving fs xs) + 2 * chainPrice I rows S v ≤ 2 * priceOn I rows (members xs) := by
  have edges := surviving_spec fs xs
  have hit : ∀ e ∈ surviving fs xs, members xs e.1 ∧ members xs e.2 :=
    fun e m => ⟨(edges e m).1,(edges e m).2.1⟩
  have actual : ∀ e ∈ surviving fs xs, (graph fs).edge e.1 e.2 := fun e m => (edges e m).2.2
  unfold cost
  rw [← h.price_length actual]
  apply integrated_chain h l p hit
  intro z m
  have q := h.snapshot m
  refine ⟨⟨?_,partition_nodup q.sound,partition_apart _ _,?_,?_,?_,
    fun e me => cross_actual q.sound me,?_⟩,?_⟩
  · have t := covers q.sound (F := members xs) root
    intro eq
    simp [eq] at t
  · intro C mem
    obtain ⟨r,_,_,rfl⟩ := in_partition.mp mem
    exact q.member r
  · intro C mem
    obtain ⟨r,_,_,cold,rfl⟩ := in_groups.mp mem
    exact q.cold r (by simp at cold; exact cold)
  · exact List.Pairwise.sublist List.filter_sublist
      (List.Pairwise.sublist List.filter_sublist h.norepeat)
  · intro C mem
    obtain ⟨r,_,met,cold,rfl⟩ := in_groups.mp mem
    have rule := q.cold r (by simp at cold; exact cold)
    exact boundary_actual conn root (h.safe fixed rule) met
  · intro C mem
    obtain ⟨r,_,_,rfl⟩ := in_partition.mp mem
    exact trace.connected (h.subtree (q.member r))

end

end Orienteering.Growth.Param
