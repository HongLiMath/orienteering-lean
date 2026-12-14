import Orienteering.GapSaving

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

namespace Gap
open Growth.Completion Growth.Param Prune Euler
variable {a b u v : V} {e : V × V} {xs ys : List V} {D : Region V}

variable {g k : Slot V} {H : Pairs V} {p : V → Rat} {fee : Rat}

variable {gs : List (Slot V)} {save : Slot V → Rat}


/-- Read the interval from left to right. A window supplies a set
of arcs, a gap supplies two vertices whose parity must be changed.
No order between individual arcs of a window is required. -/
inductive Pattern (p : V → Rat) : V → V → List (Slot V) → Pairs V → Rat → Prop where
  | nil (x) : Pattern p x x [] [] 0
  | gap {y gs H W} (g : Slot V) : Pattern p g.r y gs H W → Pattern p g.l y (g::gs) H W
  | window {x z y gs ds H W} : Parity x z ds → Pattern p z y gs H W →
      Pattern p x y gs (ds ++ H) (p z - p x + W)

variable {W : Rat} {L R : Slot V → Rat}

theorem Pattern.parity (h : Pattern p x y gs H W) : Parity x y (H ++ ends gs) := by
  induction h with
  | nil v =>
    intro z
    exact ⟨0,.zero,by simp only [List.nil_append,ends,List.map_nil,total,divergence]; grind⟩
  | @gap y gs H W g _ ih =>
    have first := Euler.base g.l g.r []
    refine Euler.transfer (Euler.concat first ih) ?_
    intro v
    change total _ (H ++ (g.l,g.r) :: ends gs) = total _ ((g.l,g.r)::(H ++ ends gs))
    rw [total_append,total,total,total_append]
    grind
  | window a _ ih =>
    rw [List.append_assoc]
    exact Euler.concat a ih

theorem Pattern.telescope (h : Pattern p x y gs H W) (L R : Slot V → Rat) :
    total (gain p L R) gs + W + total L gs + total R gs = p y - p x := by
  induction h with
  | nil => simp only [total]; grind
  | gap g _ ih => simp only [total,gain]; grind
  | window _ _ ih => grind



end Gap

end Orienteering.Discount
