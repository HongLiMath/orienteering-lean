import Orienteering.BandArrivalTailRoute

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

variable {T : List V} {gs : List (Frame V)}

omit [DecidableEq V] in
theorem turn (J : Instance V) (u v : V) (front : List V) :
    detour J u front ≤ 2*length J u v front := by
  cases front with
  | nil =>
    have h := J.nonneg u v
    rw [detour,length]
    grind
  | cons a vs =>
    have sub : vs.Sublist (vs ++ v::([]:List V)) := List.sublist_append_left _ _
    have h := shortcut_length J u a sub
    rw [join_length,length,J.symm v a] at h
    have h' := hop J u a v vs
    have le := direct_le J a v vs
    rw [detour,length]
    grind

theorem uniform_tail (hist : History J A l fs s)
    (eq : T = front ++ v::back)
    (h : ∀ z, A z = true → t ≤ c + detour J x front + 2*length J v y back +
      2*prices fs (across z v)) (fixed : A x) (last : A y) :
    t ≤ c+3*length J x y T := by
  have r := h x fixed
  have l := h y last
  have one := Rat.le_trans (hist.feasible x v) (direct_le J x v front)
  have two := hist.feasible y v
  rw [J.symm] at two
  have d := direct_le J v y back
  have det := turn J x v front
  rw [eq,join_length]
  grind

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
