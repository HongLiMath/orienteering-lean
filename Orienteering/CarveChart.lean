import Orienteering.CarveList

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}


/-- Localize the metric without bounding its aspect ratio. The new
coordinate realizes the original differences of distances from a. -/
structure Chart (V : Type) where
  I : Instance V
  a : V
  x : V
  B : Rat
  nn : 0 ≤ B

namespace Chart
variable (c : Chart V) [DecidableEq V] {u v w : V}

def retain (z : V) := decide (c.I.d c.x z ≤ c.B)
def point (z : V) := if c.retain z then z else c.x

def height := if c.I.d c.a c.x ≤ c.B then c.I.d c.a c.x else 2*c.B

def proj (z : V) :=
  if z = c.a then 0 else c.height + c.I.d c.a (c.point z) - c.I.d c.a c.x

def cost (u v : V) :=
  let h := Prune.Trim.gap (c.proj u) (c.proj v)
  let d := c.I.d (c.point u) (c.point v)
  if h ≤ d then d else h

theorem below (u v : V) : c.I.d (c.point u) (c.point v) ≤ c.cost u v := by
  unfold cost; dsimp only; split <;> grind

theorem diff (u v : V) : c.proj v - c.proj u ≤ c.cost u v := by
  unfold cost Prune.Trim.gap
  dsimp only
  split <;> split <;> grind

theorem symm (u v : V) : c.cost u v = c.cost v u := by
  simp only [cost,c.I.symm (c.point u) (c.point v),Prune.Trim.commute (c.proj u) (c.proj v)]

def metric : Instance V where
  vertices := c.I.vertices
  once := c.I.once
  complete := c.I.complete
  d := c.cost
  w z := if c.retain z then c.I.w z else 0
  positive z := by split; exact c.I.positive _; exact Rat.le_refl
  nonneg u v := Rat.le_trans (c.I.nonneg _ _) (c.below u v)
  diag u := by unfold cost Prune.Trim.gap; dsimp only; rw [c.I.diag]; grind
  symm := c.symm
  triangle u v w := by
    have tri := c.I.triangle (c.point u) (c.point v) (c.point w)
    have l := c.diff u v
    have r := c.diff v w
    have l' := c.diff v u
    have r' := c.diff w v
    rw [c.symm v u] at l'
    rw [c.symm w v] at r'
    have := c.below u v
    have := c.below v w
    let h := Prune.Trim.gap (c.proj u) (c.proj w)
    have ht : h ≤ c.cost u v + c.cost v w := by unfold h Prune.Trim.gap; split <;> grind
    change (if h ≤ _ then _ else h) ≤ _
    split <;> grind

end Chart

end Orienteering.Discount.Carve
