import Orienteering.EdgeGroups

namespace Orienteering.Growth.Param

open DP Prune Prune.Path Classical
noncomputable section
variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {s : State V} {A : V → Bool} {lam : Rat} {fs : List (Frame V)}
  {M S F : Region V} {x y v : V} {xs ys : List V} {es : Pairs V}
  {rows : V → List (Atom V)}

variable {f w : Wood V} {err : Rat} {n : Nat}

/-- Reference prices are attached to the history. The reference tree
only supplies connectivity, and the selected tree supplies incidences.
Every selected edge is charged once before doubling. -/
theorem exchanged_cost (h : History I A lam fs s) (l : Ledger I A lam fs s rows)
    (fixed : A x = true) (y : V) (zs : List V) (incl : ∀ z, A z = true → z ∈ route x y zs)
    (compatible : ∀ ⦃D⦄, h.hierarchy.block D → Connected f.graph full D)
    (trace : Blocks h.hierarchy f.graph full M)
    (conn : Connected w.graph (members xs) full) (root : x ∈ xs)
    (unique : NoRepeat w.links) (tight : CloseEdges I fs w err)
    (size : w.links.length ≤ n) (nonneg : 0 ≤ err)
    (p : Point h.hierarchy f.graph w.graph M (members xs) S v) :
    2 * cost I (w.induced xs) ≤ 2 * length I x y zs +
      4 * lam * (rewardSet I (rest (members xs) (one v)) - reward I x y zs) +
        (surcharge I rows fs x y zs + 2 * ((n : Rat) * err)) := by
  have dual := (l.comparison h x y zs (List.nil_sublist _)).spec.1
  have hit : ∀ e ∈ w.induced xs, members xs e.1 ∧ members xs e.2 :=
    fun _ m => by
      unfold members
      exact of_decide_eq_true (List.mem_filter.mp m).2
  have deg := integrated_chain h l p hit (by
    intro z m
    refine ⟨group_selected h fixed conn root unique m,?_⟩
    intro C mem
    obtain ⟨r,_,_,rfl⟩ := in_partition.mp mem
    exact trace.connected (compatible ((h.snapshot m).member r)))
  have price := charge_edges tight xs
  have card : (w.induced xs).length ≤ n := Nat.le_trans (List.length_filter_le _ _) size
  have errorBound := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr card) nonneg
  have pay := payment p (l.allocation h (X := vertices x y zs) incl) (by
    intro u
    by_cases m : M u
    · exact .inl m
    exact .inr (.inl (trace.cover trivial m)))
  rw [Strip.actual,Rat.mul_assoc 4 lam]
  unfold surcharge
  grind

theorem exchanged_bridge {a : V} {i j : Nat} {vs : List V} {Z : Region V}
    (h : History I A lam fs s) (l : Ledger I A lam fs s rows)
    (fixed : A x = true) (y : V) (zs : List V) (incl : ∀ z, A z = true → z ∈ route x y zs)
    (compatible : ∀ ⦃D⦄, h.hierarchy.block D → Connected f.graph full D)
    (trace : Blocks h.hierarchy f.graph full (members xs))
    (conn : Connected w.graph (members xs) full) (start : Z x) (finish : Z y)
    (unique : NoRepeat w.links) (tight : CloseEdges I fs w err)
    (size : w.links.length ≤ n) (nonneg : 0 ≤ err)
    (ord : Wood.Order (Charged h.hierarchy f.graph w.graph (members xs)) (members xs) Z vs)
    (slot : Slot V) (target : slot.target = reward I x y zs)
    (base : slot.base = 2 * (length I x y zs - (I.d a y - I.d a x)))
    (items : Wood.menu I w a x y i j xs vs ⊆ slot.menu) :
    Bridge slot (4 * lam) (surcharge I rows fs x y zs + 2 * ((n : Rat)*err))
      (rewardSet I Z) (rewardSet I (members xs)) := by
  apply trace_bridge ord.trace
  rintro ⟨F,v⟩ mem
  obtain ⟨whole,sub,_⟩ := ord.stage (f := w) conn mem
  obtain ⟨⟨S,pt⟩,ys,rfl,m,credit,_,price⟩ :=
    Wood.menu_covers (f := w) I a i j ord conn start finish mem
  refine ⟨_,items m,by rw [credit]; exact Rat.le_refl,?_⟩
  have ub := exchanged_cost (f := f) (w := w) h l fixed y zs incl compatible trace whole
    (sub start) unique tight size nonneg pt
  dsimp only
  rw [target,base]
  grind

end

end Orienteering.Growth.Param
