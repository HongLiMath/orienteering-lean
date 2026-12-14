import Orienteering.BinaryCompile

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}


def step (T : Tables V) (k w : Nat) (s x y : V) :=
  let d := lookup k (x,y) T.dist
  let l := lookup k (s,x) T.dist
  let r := lookup k (s,y) T.dist
  let a := radd (w+1) d.out l.out
  let u := rsub (w+1) a.out r.out
  (⟨u.out,d.work+l.work+r.work+a.work+u.work+10⟩ : Eval _)

def stepCost (k w : Nat) := 3*readCost k + 2*addCost (w+1) + 12

theorem Data.dist_holds (h : Data k T I B) (x y : V) :
    Holds k (lookup k (x,y) T.dist).out (I.d x y) := ⟨h.dist x y,h.raw.dist x y⟩

theorem Data.step_holds (h : Data k T I B) (l : radiusBits k ≤ n) (s x y : V) :
    Holds (radiusBits k) (step T k n s x y).out (Grid.step I s x y) := by
  have a := (h.dist_holds x y).add (h.dist_holds s x)
    (by unfold radiusBits at l; omega : k+k+1 ≤ n)
  simp only [step,Grid.step]
  exact a.sub (h.dist_holds s y) l

theorem rsub_work (k : Nat) (p q : Fraction) : (rsub k p q).work ≤ addCost k + 2 :=
  Nat.add_le_add_right (radd_work k p (negative q)) _

theorem Data.step_work (h : Data k T I B) (n : Nat) (s x y : V) :
    (step T k n s x y).work ≤ stepCost k n := by
  have r := h.dist_work s y
  have b := h.dist_work s x
  have d := h.dist_work x y
  have a := radd_work (n+1) (lookup k (x,y) T.dist).out (lookup k (s,x) T.dist).out
  have v := rsub_work (n+1)
    (radd (n+1) (lookup k (x,y) T.dist).out (lookup k (s,x) T.dist).out).out
    (lookup k (s,y) T.dist).out
  simp only [step,stepCost]
  omega

def compareStep (T : Tables V) (k w : Nat) (s x y : V) :=
  let l := lookup k (s,x) T.dist
  let r := lookup k (s,y) T.dist
  let v := less (w+1) l.out r.out
  (⟨v.out,l.work+r.work+v.work+4⟩ : Eval _)

theorem Data.compare_step (h : Data k T I B) (l : k ≤ n) (s x y : V) :
    (compareStep T k n s x y).out = true ↔ I.d s x < I.d s y := by
  simp only [compareStep]
  exact ((h.dist_holds s x).mono l).lt ((h.dist_holds s y).mono l)

end Orienteering.Binary
