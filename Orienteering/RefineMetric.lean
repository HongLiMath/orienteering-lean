import Orienteering.RefineList

namespace Orienteering.Refine
open Growth Prune Prune.Trim Growth.Cuts
variable {V : Type} {I : Instance V} {x y z v w : V} {xs ys vs : List V}
  {n k m : Nat} {t r s : Rat}

/-- Embed original vertices by their distance vectors. The line segment
between the vectors gives a simultaneous subdivision of every edge. -/
def interpolant (I : Instance V) (x y : V) (n k : Nat) (v : V) :=
  I.d x v + (k:Rat)*((I.d y v - I.d x v)/((n+1:Nat):Rat))

def coordOf (I : Instance V) : Node V n → V → Rat
  | .inl x => I.d x
  | .inr (x,y,i) => interpolant I x y n (i.val+1)

def dist (I : Instance V) (p q : Node V n) :=
  Growth.peak (fun z => gap (coordOf I p z) (coordOf I q z)) I.vertices

theorem dist_le {p q : Node V n} (nn : 0 ≤ r)
    (each : ∀ z, gap (coordOf I p z) (coordOf I q z) ≤ r) :
    dist I p q ≤ r :=
  Growth.Completion.Restricted.Series.Loops.peak_le _ nn (fun v _ => each v)

theorem coord_le (I : Instance V) (p q : Node V n) (z : V) :
    gap (coordOf I p z) (coordOf I q z) ≤ dist I p q :=
  Growth.peak_ge (fun z => gap (coordOf I p z) (coordOf I q z)) (I.complete z)

theorem diagonal (I : Instance V) (p : Node V n) : dist I p p = 0 := by
  apply Rat.le_antisymm _ (Growth.peak_nonneg ..)
  apply dist_le Rat.le_refl
  intro z; unfold gap; split <;> grind

theorem symmetric (I : Instance V) (p q : Node V n) : dist I p q = dist I q p := by
  unfold dist
  congr 1
  funext z
  exact commute _ _

theorem triangle (I : Instance V) (p q r : Node V n) :
    dist I p r ≤ dist I p q + dist I q r := by
  have a : 0 ≤ dist I p q := Growth.peak_nonneg ..
  have b : 0 ≤ dist I q r := Growth.peak_nonneg ..
  apply dist_le (by grind)
  intro z
  have u := coord_le I p q z
  have w := coord_le I q r z
  unfold gap at u w ⊢
  split at u <;> split at w <;> split <;> grind

def payout (I : Instance V) : Node V n → Rat
  | .inl x => I.w x
  | .inr _ => 0

def subdivide (I : Instance V) (n : Nat) : Instance (Node V n) where
  vertices := all I n
  once := all_once I n
  complete := all_mem I n
  d := dist I
  diag := diagonal I
  symm := symmetric I
  nonneg _ _ := Growth.peak_nonneg ..
  triangle := triangle I
  w := payout I
  positive z := by cases z; exact I.positive _; exact Rat.le_refl

theorem original (I : Instance V) (n : Nat) (x y : V) :
    (subdivide I n).d (.inl x) (.inl y) = I.d x y := by
  apply Rat.le_antisymm
  · apply dist_le (I.nonneg x y)
    intro z
    change gap (I.d x z) (I.d y z) ≤ _
    have a := I.triangle x y z
    have b := I.triangle y x z
    rw [I.symm y x] at b
    unfold gap; split <;> grind
  have k := coord_le I (n := n) (.inl x) (.inl y) y
  change gap (I.d x y) (I.d y y) ≤ _ at k
  rw [I.diag,commute,gap,if_pos (I.nonneg x y)] at k
  change _ ≤ dist I (.inl x : Node V n) (.inl y)
  grind

end Orienteering.Refine
