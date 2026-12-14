import Orienteering.BandArrivalCovered

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

open Growth.Completion.Virtual
variable {H H' : Pairs V} {ls zs : List V} {o : V}

namespace Sweep
variable {φ ψ : Prune.Region V → Rat} {C : Rat}
variable {q E extra : Nat} {sc : Scales (extra+3) (variationFactor q) E}
variable {F G : Pairs V} {front back : List V} {goal : Rat}
namespace Common
open Classical
noncomputable section
variable {D : Prune.Region V} {X Y : List V}
open Pivot.Contact
namespace Arrival
variable {d : Frame V} {K Z₀ : List V} {W : Pairs V}

theorem right_covered (J : Instance V) (fixed : A x) (pos : 0 ≤ r)
    (y : V) (H G : Pairs V) :
    let fs := (Growth.run J A r).periods
    let K := Growth.Completion.keep J G fs
    ∀ z ∈ order J x y A H G r, covered J fs K z := by
  intro fs K z hz
  have hist := (record J A pos).1
  have pr := pruned hist G
  have mem := (tidy_sublist x y _).subset (List.mem_filter.mp hz).1
  obtain ⟨w,m,eq⟩ := List.mem_map.mp mem
  have id : retract x (mask J (J.d x) [] 0) w = w := rfl
  rw [id] at eq
  subst z
  let b := plan J (J.d x) x y [] 0 [] G
  change w ∈ b.choose J K (real J G fs K) at m
  rw [Plan.choose,if_neg (fun h => Nat.lt_irrefl 0 h.1)] at m
  have ok : ∀ e, b.allowed e = true := fun _ => rfl
  exact walk_sub (P:=covered J fs K) (.inl (pr.fixed fixed)) (correct ok hist pr) y w m

theorem order_cost (J : Instance V) (fixed : A x) (pos : 0 ≤ r)
    (y : V) (H G : Pairs V) :
    let fs := (Growth.run J A r).periods
    let K := Growth.Completion.keep J G fs
    costOn fs (order J x y A H G r ++ K) ≤ costOn fs K :=
  covered_cost (record J A pos).1 (right_covered J fixed pos y H G)

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
