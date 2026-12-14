import Orienteering.BinaryPrize

namespace Orienteering.Binary

open Bits
variable {V X : Type} {I : Instance V} {N H k n b j : Nat} {B : Rat}
  {a s t : V} {xs ys : List V} {ps : List (List V)}

variable [DecidableEq V] {T : Tables V}


def evaluate (T : Tables V) (k : Nat) (s t : V) (xs : List V) :=
  collect T k (route s t xs) T.vertices

theorem Data.evaluate_correct (h : Data k T I B) (s t : V) (xs : List V) :
    Represents (evaluate T k s t xs).out (reward I s t xs) := by
  rw [evaluate,h.vertices]
  exact h.collect_correct _ h.size

theorem Data.evaluate_fits (h : Data k T I B) (s t : V) (xs : List V) :
    Within (width k+1) (evaluate T k s t xs).out :=
  (h.evaluate_correct s t xs).fits (h.prize_size (route s t xs) h.size)

theorem Data.evaluate_work (h : Data k T I B) (s t : V) (le : xs.length ≤ k+1) :
    (evaluate T k s t xs).work ≤ k*collectStep k+1 := by
  have l : (route s t xs).length ≤ k+3 := by
    simp only [route,List.length_cons,List.length_append,List.length_nil]; omega
  rw [evaluate,h.vertices]
  exact Nat.le_trans (h.collect_work l _) (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ h.size) 1)

/-- Use the original budget and preserve the strict tie rule. -/
def prefer (T : Tables V) (k : Nat) (s t : V) (xs ys : List V) : Eval Bool :=
  let d := travel T k s t xs
  let u := evaluate T k s t xs
  let v := evaluate T k s t ys
  let ok := atMost (width k+1) d.out T.budget
  let more := less (width k+1) v.out u.out
  ⟨ok.out && more.out,d.work+u.work+v.work+ok.work+more.work+4*(xs.length+ys.length+4)⟩

theorem Data.prefer_iff (h : Data k T I B) (s t : V) (l : xs.length ≤ k+1) (ys : List V) :
    (prefer T k s t xs ys).out = true ↔
      Orienteering.length I s t xs ≤ B ∧ reward I s t ys < reward I s t xs := by
  have d := h.travel_correct s t l
  have ok := atMost_iff (d.fits (h.travel_size s t l))
    (h.money.fits (h.budget.mono (width_ge k))) d h.money
  have better := less_iff (h.evaluate_fits s t ys) (h.evaluate_fits s t xs)
    (h.evaluate_correct s t ys) (h.evaluate_correct s t xs)
  simp only [prefer,Bool.and_eq_true,ok,better]

def preferCost (k : Nat) := (k+1)*travelStep k + readCost k +
  2*(k*collectStep k+1) + 2*lessCost (width k+1) + 2 + 4*(k+k+6)

theorem Data.prefer_work (h : Data k T I B) (s t : V)
    (l : xs.length ≤ k+1) (w : ys.length ≤ k+1) :
    (prefer T k s t xs ys).work ≤ preferCost k := by
  have a := h.evaluate_work s t l
  have b := h.evaluate_work s t w
  have c := h.travel_work s t xs
  have le := Nat.mul_le_mul_right (travelStep k) l
  simp only [prefer,preferCost,atMost,less_work]
  omega

end Orienteering.Binary
