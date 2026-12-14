import Orienteering.BandPrefixJoint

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
namespace Prefix
variable {entry : Rat × Rat} {quotes : List (Rat × Rat)}

omit [DecidableEq V] in
theorem round_trip (J : Instance V) (u : V) (hit : v ∈ front) :
    2*J.d u v ≤ detour J u front := by
  cases front with
  | nil => contradiction
  | cons z vs =>
    rw [detour]
    rcases List.mem_cons.mp hit with eq|m
    · subst z
      have := direct_le J u v vs
      grind
    obtain ⟨as,bs,rfl⟩ := List.append_of_mem m
    rw [join_length]
    have := direct_le J u v as
    have := direct_le J v z bs
    have h := J.triangle u z v
    rw [J.symm z v] at h
    grind

def prefixFee (I J : Instance V) (x y u : V) (l : Rat) (front : List V) :=
  4*l*(value J J.vertices-reward I x y [])+prior J u front+detour J u front

theorem fee_le {d : List V × V} (I J : Instance V) (pos : 0 ≤ l)
    (pin : u = x ∨ u = y) (hit : d.2 ∈ front) :
    leafFee I J x y u l front d ≤ prefixFee I J x y u l front := by
  have sub : lower J d ≤ value J J.vertices := value_mono J (fun w _ => J.complete w)
  have le := Rat.mul_le_mul_of_nonneg_left
    (show lower J d-reward I x y [] ≤ value J J.vertices-reward I x y [] by grind) pos
  have distance := round_trip J u hit
  have near : nearLeaf J x y d ≤ J.d u d.2 := by
    change (if J.d x d.2 ≤ J.d y d.2 then J.d x d.2 else J.d y d.2) ≤ J.d u d.2
    split <;> grind
  unfold leafFee prefixFee
  grind

end Prefix
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
