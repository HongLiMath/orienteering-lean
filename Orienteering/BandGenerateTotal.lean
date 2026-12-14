import Orienteering.BandGenerateUse

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

namespace Generate
open Growth.Meter Refine Poly
variable {W U : Type} {n k : Nat} {qs ds : List (V × V)}

open Program Growth.Param
variable [DecidableEq V]

def byRadius (I : Instance V) (a b : V) (k : Nat) (R : Rat) :=
  Param.visits (fun i => Param.visits (fun j =>
    let J := Cuts.muted I (Scales.regionMask I a i j)
    Param.visits (fun y => (inputs J a R (Strip.loc a b i) y k).work) I.vertices) (Strip.states I)) (Strip.states I)

def radiusCap (k n : Nat) :=
  Strip.space n * (Strip.space n * (n * (inputCost k n)))

theorem byRadius_bound (I : Instance V) (a b : V) (k : Nat) (R : Rat) :
    byRadius I a b k R ≤ radiusCap k I.vertices.length := by
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (Strip.states_le I))
  intro i _
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (Strip.states_le I))
  intro j _
  apply Param.visits_bound
  intro y _
  let J := Cuts.muted I (Scales.regionMask I a i j)
  exact inputs_bound J a R (Strip.loc a b i) y k

theorem radius_poly (k : Nat) : Poly (radiusCap k) := by
  have ph : Poly Strip.space := (constant 2).plus (square.times (constant 2))
  exact ph.times (ph.times (input.times (input_poly k)))

def preparationWork (I : Instance V) (a b : V) :=
  Param.visits (fun z : V × V =>
    Param.visits (byRadius I z.1 z.2 (extraSlots/2+1)) (Grid.radii I)) (queries I a b)

theorem preparation_total :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V),
      preparationWork I a b ≤ C*(I.vertices.length+1)^d := by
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
      inspected I a b B + Shared.growthWork I a b + preparationWork I a b ≤ C*(I.vertices.length+1)^d := by
  obtain ⟨C,d,p⟩ := Shared.combined_bound
  obtain ⟨D,e,q⟩ := preparation_total
  have f : Poly (fun n => C*(n+1)^d) := ⟨C,d,fun _ => Nat.le_refl _⟩
  have g : Poly (fun n => D*(n+1)^e) := ⟨D,e,fun _ => Nat.le_refl _⟩
  obtain ⟨U,t,up⟩ := f.plus g
  exact ⟨U,t,fun V _ I a b B =>
    Nat.le_trans (Nat.add_le_add (p V I a b B) (q V I a b)) (up I.vertices.length)⟩



end Generate

end Orienteering.Discount.Carve.Band.Boundary
