import Orienteering.SeriesConnect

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


omit [DecidableEq V] in
theorem Reduced.fee (d : Reduced I es κ H) (pos : ∀ e, 0 ≤ Discount.residual (metric I) bs₀ e) :
    objective (metric I) bs₀ 1 H ≤ objective (metric I) bs₀ 1 es + κ := by
  obtain ⟨p,q,sub,eq,le⟩ := d
  have bound := path_objective sub (show (es ++ []).Perm es by simp) pos
  let pay := fun (b : Discount.Block V) (ds : Pairs V) =>
    b.weight * (if Discount.load b ds ≤ 2*1 then Discount.load b ds else 2*1)
  have inc : total (fun b => pay b p) bs₀ ≤ total (fun b => pay b H) bs₀ := by
    apply Prune.Path.compare_sum
    intro b _
    apply Rat.mul_le_mul_of_nonneg_left _ b.pos
    have more : Discount.load b p ≤ Discount.load b H := by
      unfold Discount.load
      rw [perm_total eq,total_append]
      have := total_nonneg q (f := crosses b) (fun e _ => by unfold crosses; split <;> grind)
      grind
    split <;> split <;> grind
  refine Rat.le_trans ?_ (Rat.add_le_add_right.mpr bound)
  unfold objective
  rw [perm_total eq (metric I),total_append]
  unfold pay at inc
  grind

def earned (bs₀ : List (Discount.Block V)) (H : Pairs V) :=
  total (fun b => if Discount.touches b H then 2*b.weight else 0) bs₀

omit [DecidableEq V] in
theorem objective_le (I : Instance V) (bs₀ : List (Discount.Block V)) (sub : H ⊆ H') :
    total (metric I) H - earned bs₀ H' ≤ objective (metric I) bs₀ 1 H := by
  unfold objective
  suffices k : total (fun b => b.weight * (if Discount.load b H ≤ 2*1 then
      Discount.load b H else 2*1)) bs₀ ≤ earned bs₀ H' by grind
  apply Prune.Path.compare_sum
  intro b _
  by_cases hit : Discount.touches b H'
  · rw [if_pos hit, Rat.mul_comm 2 b.weight]
    apply Rat.mul_le_mul_of_nonneg_left _ b.pos
    split <;> grind
  have no : ¬Discount.touches b H := by
    intro visit
    obtain ⟨e,m,a⟩ := List.any_eq_true.mp visit
    exact hit (List.any_eq_true.mpr ⟨e,sub m,a⟩)
  rw [if_neg hit,miss_load no,if_pos (by grind),Rat.mul_zero]
  exact Rat.le_refl


end Series

end Restricted

end Orienteering.Growth.Completion
