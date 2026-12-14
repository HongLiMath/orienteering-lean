import Orienteering.BandWindowCalls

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
namespace Metered
open Refine Poly
namespace Windows
open Scales Growth.Completion.Restricted.Series.Landmarks
variable {q E slots extra : Nat}
open Growth.Completion.Restricted.Series Growth.Cuts Reserve
variable (sc : Scales (extra+3) (variationFactor q) E)

open Program
variable {sc} {cap : Nat → Nat} {fee : Cost V sc}

def byRadius (fee : Cost V sc) (I : Instance V) (a : V) (R : Rat) :=
  Param.visits (fun i => Param.visits (fun j =>
    let J := Cuts.muted I (Scales.regionMask I a i j)
    Param.visits (fun _ => libraries fee J a R) I.vertices) (Strip.states I)) (Strip.states I)

def radiusCost (sc : Scales (extra+3) (variationFactor q) E) (cap : Nat → Nat) (n : Nat) :=
  Strip.space n * (Strip.space n * (n * libraryCost sc cap n))

theorem radius_poly (sc : Scales (extra+3) (variationFactor q) E) (p : Poly cap) :
    Poly (radiusCost sc cap) := by
  have h : Poly Strip.space := (constant 2).plus (square.times (constant 2))
  exact h.times (h.times (input.times (library_poly sc p)))

theorem byRadius_le (h : Bounded sc fee cap) (I : Instance V) (a : V) (R : Rat) :
    byRadius fee I a R ≤ radiusCost sc cap I.vertices.length := by
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (Strip.states_le I))
  intro i _
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (Strip.states_le I))
  intro j _
  apply Param.visits_bound
  exact fun _ _ => libraries_le h (Cuts.muted I (Scales.regionMask I a i j)) a R

def sumWork (fee : Cost V sc) (I : Instance V) (a b : V) :=
  Param.visits (fun z : V × V =>
    Param.visits (byRadius fee I z.1) (Grid.radii I)) (queries I a b)

theorem total (sc : Scales (extra+3) (variationFactor q) E)
    (fee : ∀ V : Type, [DecidableEq V] → Cost V sc)
    (costs : ∀ (V : Type) [DecidableEq V], Bounded sc (fee V) cap) (pc : Poly cap) :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V),
      sumWork (fee V) I a b ≤ C*(I.vertices.length+1)^d := by
  have p := (input.times (constant 2)).times
    ((input.times input).times (radius_poly sc pc))
  obtain ⟨C,d,h⟩ := p
  refine ⟨C,d,?_⟩
  intro V _ I x y
  refine Nat.le_trans ?_ (h I.vertices.length)
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (queries_le I x y))
  intro z _
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (Grid.radius_count I))
  exact fun R _ => byRadius_le (costs V) I z.1 R

end Windows
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
