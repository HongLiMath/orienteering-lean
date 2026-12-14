import Orienteering.BandSpliceRows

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
open Program Growth.Param


def byRadius (I : Instance V) (a b : V) (k : Nat) (R : Rat) :=
  Param.visits (fun i => Param.visits (fun j =>
    let J := Cuts.muted I (Scales.regionMask I a i j)
    Param.visits (fun y => allRows J (Strip.loc a b i) y R k) I.vertices) (Strip.states I)) (Strip.states I)

def radiusCap (k n : Nat) :=
  Strip.space n * (Strip.space n * (n * (rowsCost k n)))

theorem byRadius_bound (I : Instance V) (a b : V) (k : Nat) (R : Rat) :
    byRadius I a b k R ≤ radiusCap k I.vertices.length := by
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (Strip.states_le I))
  intro i _
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (Strip.states_le I))
  intro j _
  apply Param.visits_bound
  intro y _
  let J := Cuts.muted I (Scales.regionMask I a i j)
  exact all_le J (Strip.loc a b i) y R k

theorem radius_poly (k : Nat) : Poly (radiusCap k) := by
  have ph : Poly Strip.space := (constant 2).plus (square.times (constant 2))
  exact ph.times (ph.times (input.times (rows_poly k)))

def promotionWork (I : Instance V) (a b : V) :=
  Param.visits (fun z : V × V =>
    Param.visits (byRadius I z.1 z.2 (extraSlots/2+1)) (Grid.radii I)) (queries I a b)

theorem promotion_total :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V),
      promotionWork I a b ≤ C*(I.vertices.length+1)^d := by
  have p := (input.times (constant 2)).times
    ((input.times input).times (radius_poly (extraSlots/2+1)))
  obtain ⟨C,d,h⟩ := p
  refine ⟨C,d,?_⟩
  intro V _ I x y
  refine Nat.le_trans ?_ (h I.vertices.length)
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (queries_le I x y))
  intro z _
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (Grid.radius_count I))
  exact fun R _ => byRadius_bound I z.1 z.2 _ R

theorem combined_bound :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V) (B : Rat),
      inspected I a b B + Shared.growthWork I a b + Generate.preparationWork I a b + promotionWork I a b ≤ C*(I.vertices.length+1)^d := by
  obtain ⟨C,d,p⟩ := Generate.combined_bound
  obtain ⟨D,e,q⟩ := promotion_total
  have f : Poly (fun n => C*(n+1)^d) := ⟨C,d,fun _ => Nat.le_refl _⟩
  have g : Poly (fun n => D*(n+1)^e) := ⟨D,e,fun _ => Nat.le_refl _⟩
  obtain ⟨U,t,up⟩ := f.plus g
  exact ⟨U,t,fun V _ I a b B =>
    Nat.le_trans (Nat.add_le_add (p V I a b B) (q V I a b)) (up I.vertices.length)⟩
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
