import Orienteering.GroupBound

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}

namespace Reserve
variable {g t : Rat} {pack : List (Block V)} {u v : V} {base : V → Bool} {q : Trip V}


theorem probe_keeps (I : Instance V) (t : Rat) (n : Nat) (eq : s.rep x = s.rep y) :
    (probe I s t n).rep x = (probe I s t n).rep y := by
  induction n generalizing s t with
  | zero => exact eq
  | succ n ih =>
    rw [probe]
    split
    · exact eq
    next o _ =>
      split
      · exact ih _ (coarser I s o eq)
      exact eq

theorem inside_merged (m : b ∈ increments (simulate I s n).periods)
    (early : Divides (probe I s t n) b) (mx : b.mask x) (my : b.mask y) :
    (probe I s t n).rep x = (probe I s t n).rep y := by
  induction n generalizing s t with
  | zero => contradiction
  | succ n ih =>
    cases k : next I s with
    | none => simp [simulate,k,increments] at m
    | some o =>
      by_cases le : o.1 ≤ t
      · simp only [simulate,k,increments,List.flatMap_cons,List.mem_append] at m
        simp only [probe,k,if_pos le] at early ⊢
        rcases m with now | later
        · obtain ⟨r,_,rfl⟩ := List.mem_map.mp now
          have p : s.rep x = s.rep r := of_decide_eq_true mx
          have q : s.rep y = s.rep r := of_decide_eq_true my
          exact probe_keeps I _ _ (coarser I s o (p.trans q.symm))
        exact ih later early
      simp only [probe,k,if_neg le] at early
      exact False.elim (not_split m early)

theorem short_edge (pos : 0 ≤ lam) (tp : 0 ≤ t)
    (e : (completeTree I A lam).graph.edge x y)
    (eq : (sample I A lam t).rep x = (sample I A lam t).rep y) :
    I.d x y ≤ 2*t := by
  let fs := (run I A lam).periods
  let F (b : Block V) := b.mask x ≠ b.mask y
  have one (v : V) : total (chargedAt F v) (increments fs) ≤ t :=
    early_bound (Growth.initial I A pos) tp (fun _ _ f => ⟨x,y,eq,f⟩) v
  have h := (record I A pos).1
  rw [← h.tight e,← incremental_price h]
  have split (b : Block V) : b.weight * crosses b (x,y) =
      chargedAt F x b + chargedAt F y b := by
    cases p : b.mask x <;> cases q : b.mask y <;>
      simp [chargedAt,F,crosses,p,q] <;> grind
  have add := congr_total (increments fs) (fun b _ => split b)
  rw [Prune.Path.add_sum] at add
  change total _ (increments fs) ≤ _
  rw [add]
  have := one x
  have := one y
  grind


end Reserve

end Orienteering.Discount
