import Orienteering.BandMaterial
import Orienteering.BandTight

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Program Poly
variable [DecidableEq V] {q E extra : Nat}

def oneTable (s : Scales (extra+3) (variationFactor q) E)
    (I : Instance V) (a b : V) (R : Rat) :=
  Param.visits (fun i => Param.visits (fun j =>
    let J := Cuts.muted I (Scales.regionMask I a i j)
    Param.visits (fun y => material s J a R (extra/2+1) +
      (1 + Param.visits (fun w => 2+w.length) (s.library J a R (Strip.loc a b i) y)) +
      Param.visits (fun w => 2+w.length) (Boundary.Whole.Expanded.schedule J a R (Strip.loc a b i) y (extra/2+1)) +
      Boundary.Whole.Expanded.scan J a R (Strip.loc a b i) y (extra/2+1))
      I.vertices) (Strip.states I)) (Strip.states I)

def oneBound (s : Scales (extra+3) (variationFactor q) E) (n : Nat) :=
  let step := materialBound s (extra/2+1) n + (1+s.listBound n * (2+n)) +
    Boundary.Whole.Expanded.bound (extra/2+1) n * (2+n) + Boundary.Whole.Expanded.scanBound (extra/2+1) n
  Strip.space n * (Strip.space n * (n * step))

theorem one_poly (s : Scales (extra+3) (variationFactor q) E) : Poly (oneBound s) := by
  have h : Poly Strip.space := (constant 2).plus (square.times (constant 2))
  have item := (material_poly s (extra/2+1)).plus
    ((constant 1).plus (s.list_poly.times ((constant 2).plus input)))
  have added := (Boundary.Whole.Expanded.bound_poly (extra/2+1)).times ((constant 2).plus input)
  exact h.times (h.times (input.times ((item.plus added).plus (Boundary.Whole.Expanded.scan_poly (extra/2+1)))))

theorem one_le_bound (s : Scales (extra+3) (variationFactor q) E)
    (I : Instance V) (a b : V) (R : Rat) :
    oneTable s I a b R ≤ oneBound s I.vertices.length := by
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (Strip.states_le I))
  intro i _
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (Strip.states_le I))
  intro j _
  apply Param.visits_bound
  intro y _
  let J := Cuts.muted I (Scales.regionMask I a i j)
  refine Nat.add_le_add ?_ (Boundary.Whole.Expanded.scan_le J a R (Strip.loc a b i) y (extra/2+1))
  refine Nat.add_le_add ?_ (Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _
    (Boundary.Whole.Expanded.schedule_le J a R (Strip.loc a b i) y (extra/2+1))))
  · apply Nat.add_le_add (material_le s J a R (extra/2+1))
    apply Nat.add_le_add (Nat.le_refl 1)
    refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _
      (s.list_count J a (Strip.loc a b i) y R))
    exact fun w m => Nat.add_le_add_left (s.list_short J a (Strip.loc a b i) y R w m).2 2
  exact fun w mem => Nat.add_le_add_left (Boundary.Whole.Expanded.schedule_short mem) 2

/-- Network scans and materialization of the window candidates at all
endpoint queries and all radii, charged at the fixed parameters. -/
def work (I : Instance V) (a b : V) (B : Rat) :=
  chosen.combinedScans I a b B +
  Param.visits (fun z : V × V =>
    Param.visits (oneTable chosen I z.1 z.2) (Grid.radii I)) (queries I a b)

theorem uniform_work :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V) (B : Rat),
      work I a b B ≤ C*(I.vertices.length+1)^d := by
  have extra := (input.times (constant 2)).times ((input.times input).times (one_poly chosen))
  obtain ⟨C,d,h⟩ := chosen.combinedLimit_poly.plus extra
  refine ⟨C,d,?_⟩
  intro V _ I x y B
  refine Nat.le_trans (Nat.add_le_add (chosen.combined_le I x y B) ?_) (h _)
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (queries_le I x y))
  intro z _
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (Grid.radius_count I))
  exact fun R _ => one_le_bound chosen I z.1 z.2 R

end Orienteering.Discount.Carve.Band
