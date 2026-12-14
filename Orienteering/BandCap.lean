import Orienteering.BandTotal

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

namespace Prefix
variable {U W : Type}

/-- Bound each input of a concatenation before allocating its result. -/
def join (m : Nat) (us ws : List U) :=
  (us.take m ++ ws.take m).take m

theorem join_eq (m : Nat) (us ws : List U) :
    join m us ws = (us ++ ws).take m := by
  unfold join
  rw [List.take_append,List.take_take,List.length_take,List.take_take,List.take_append]
  have h : m - min m us.length = m - us.length := by omega
  rw [h,Nat.min_eq_left (Nat.le_refl _),Nat.min_eq_left (by omega : m-us.length ≤ m)]

def collectRows (m : Nat) (f : U → List W) : List U → List W
  | [] => []
  | u::us => join m (f u) (collectRows m f us)

theorem collect_eq (m : Nat) (f : U → List W) (us : List U) :
    collectRows m f us = (us.flatMap f).take m := by
  induction us with
  | nil => simp [collectRows]
  | cons u us ih =>
    rw [collectRows,ih,List.flatMap_cons,← join_eq]
    simp only [join,List.take_take,Nat.min_self]

theorem collect_short (m : Nat) (f : U → List W) (us : List U) :
    (collectRows m f us).length ≤ m := by
  rw [collect_eq,List.length_take]
  exact Nat.min_le_left _ _

theorem collect_prefix (m : Nat) (f g : U → List W)
    (eq : ∀ x, g x = (f x).take m) (us : List U) :
    collectRows m g us = (us.flatMap f).take m := by
  induction us with
  | nil => simp [collectRows]
  | cons u us ih =>
    rw [collectRows,ih,eq,List.flatMap_cons,← join_eq]
    simp only [join,List.take_take,Nat.min_self]

end Prefix

end Orienteering.Discount.Carve.Band
