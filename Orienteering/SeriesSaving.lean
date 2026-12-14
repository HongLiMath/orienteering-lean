import Orienteering.SeriesMargin

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

variable {b : Plan V} {W β : Rat} {L R : Discount.Gap.Slot V → Rat}
  {anchors ys zs : List V} {slot : DP.Slot V} {μ err : Rat}

namespace Restricted
variable {B X C Y : Region V} {J : Region V → Prop} {d : Frame V} {ε : Rat} {u : V}

namespace Series
open Virtual Return
variable {l r limit η τ δ : Rat} {H' H₀ H₁ ds qs : Pairs V} {us ws : V → List (Atom V)} {m n k : Nat} {js : List Job} {rs ls : List V} {hs : List (Pairs V)}

open Discount
variable {ms ns : Moves V} {a h w' : V} {e : V × V} {D₀ D₁ κ : Rat}
  {z₀ : Zone V} {ts ps₀ : List (Trip V)} {j₀ : Group V} {old new : Pairs V}

variable {e₀ : Trip V} {α : Rat} {P : Pairs V → Prop}

variable {bs₀ cs : List (Discount.Block V)} {c₀ : Discount.Block V} {jobs : List (Group V)}
  {sol alt : Group V → List (Trip V)} {walks : Group V → Pairs V} {p₀ : Nat}

variable {amount : Group V → Rat} {other : List (Group V)} {rng : Group V → V}

variable {gs₀ : List (Gap.Slot V)} {x₀ y₀ : V} {devs links : Pairs V} {R₀ ρ : Rat}

variable {d₀ : Layout V} {g₀ : Gap.Slot V}

namespace Loops
open Classical
variable {K U₀ : Pairs V} {φ : Pairs V → Rat} {limit₀ excess₀ : Rat} {z₁ : Trip V} {rings : List (Trip V)}


noncomputable def saving (I : Instance V) (fs : List (Frame V)) (anchors : List V) (H : Pairs V) :=
  4*prices fs (unit H anchors) - total (metric I) H

omit [DecidableEq V] in

theorem credit_union (H K : Pairs V) (anchors : List V) (D : Region V) :
    credit (H ++ K) anchors D ↔ credit H anchors D ∨ credit K anchors D := by
  have on (x) : onPath (H ++ K) x ↔ onPath H x ∨ onPath K x := by
    simp [onPath,or_and_right,exists_or]
  simp only [credit,hits,on,or_and_right,exists_or]

omit [DecidableEq V] in
theorem credit_mono (sub : H ⊆ K) (anchors : List V) (D : Region V) :
    credit H anchors D → credit K anchors D := by
  rintro ⟨⟨x,⟨e,m,s⟩,h⟩,no⟩
  exact ⟨⟨x,⟨e,sub m,s⟩,h⟩,no⟩

theorem gain_mono (hist : History I A lam fs s) (sub : H ⊆ K) (anchors : List V) :
    prices fs (unit H anchors) ≤ prices fs (unit K anchors) := by
  rw [← price_table hist,← price_table hist]
  apply Prune.Path.compare_sum
  intro b _
  apply Rat.mul_le_mul_of_nonneg_right _ b.pos
  have := credit_mono sub anchors (accepts b.mask)
  unfold unit
  split <;> split <;> grind

theorem add_cost (hist : History I A lam fs s) (anchors : List V) (H K : Pairs V) :
    saving I fs anchors H - total (metric I) K ≤ saving I fs anchors (H ++ K) ∧
    saving I fs anchors K - total (metric I) H ≤ saving I fs anchors (H ++ K) := by
  have l := gain_mono hist (H := H) (K := H ++ K) (fun _ m => List.mem_append.mpr (.inl m)) anchors
  have r := gain_mono hist (H := K) (K := H ++ K) (fun _ m => List.mem_append.mpr (.inr m)) anchors
  unfold saving
  rw [total_append]
  grind

theorem perm_eq (hist : History I A lam fs s) (anchors : List V) (p : H.Perm H') :
    saving I fs anchors H = saving I fs anchors H' := by
  unfold saving
  rw [perm_total p (metric I),Rat.le_antisymm (gain_mono hist p.subset anchors)
    (gain_mono hist p.symm.subset anchors)]

/-- The value of another closed walk can only decrease as more
paths are already in place. The same statement holds for any edges. -/
theorem diminishing (hist : History I A lam fs s) (sub : H ⊆ K)
    (anchors : List V) (es : Pairs V) :
    saving I fs anchors (K ++ es) - saving I fs anchors K ≤
    saving I fs anchors (H ++ es) - saving I fs anchors H := by
  have le : prices fs (unit (K ++ es) anchors) - prices fs (unit K anchors) ≤
      prices fs (unit (H ++ es) anchors) - prices fs (unit H anchors) := by
    rw [← price_table hist,← price_table hist,← price_table hist,← price_table hist,
      ← Prune.sum_sub,← Prune.sum_sub]
    apply Prune.Path.compare_sum
    intro b _
    have same (x y z : Rat) : x*z-y*z=(x-y)*z := by grind
    rw [same,same]
    apply Rat.mul_le_mul_of_nonneg_right _ b.pos
    have := credit_mono sub anchors (accepts b.mask)
    simp only [unit,credit_union]
    split <;> split <;> split <;> split <;> grind
  unfold saving
  rw [total_append,total_append]
  grind


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
