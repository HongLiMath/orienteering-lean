import Orienteering.BinaryGuesses

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}


/-- The two tests for monotone edges, with exact rounding for the
edge that survives. Both endpoints are found by indices into the
original vertex list. -/
def proposal (T : Tables V) (k w d : Nat) (s t : V) (price step₀ : Fraction)
    (i j : Nat) : Eval (List (Arc V)) :=
  let x := Binary.locate T s t i
  let y := Binary.locate T s t j
  let f := compareStep T k w s x y
  let r := step T k w s x y
  let test := atMost (w+1) r.out price
  let c := single T k y
  let a := roundUp w r.out step₀ d
  let z : Arc V := ⟨i,j,a.out,[x],c.out⟩
  ⟨if f.out && test.out then [z] else [],
    f.work+r.work+test.work+c.work+a.work+16*(k+1)⟩

def optionArc (I : Instance V) (s t : V) (R : Rat) (i j : Nat) : List (DP.Arc V) :=
  if Grid.legal I s t R i j then [Grid.arc I s t R i j] else []

structure Ready (k w N : Nat) : Prop where
  distances : radiusBits k ≤ w
  rewards : width k ≤ w
  scale : Program.columns N + tickBits N (radiusBits k) ≤ w

theorem Ready.key (u : Ready k n m) : k ≤ n := Nat.le_trans (width_ge k) u.rewards

theorem Data.proposal_correct (h : Data k T I B) (s t : V) (i j : Nat)
    (v : Ready k n (Grid.size I)) (f : Holds (radiusBits k) p R)
    (d : Holds (tickBits (Grid.size I) (radiusBits k)) q (Grid.unit I R)) :
    Paired (Edge n) (proposal T k n (Grid.cap I) s t p q i j).out
      (optionArc I s t R i j) := by
  let x := Grid.vertex I s t i
  let y := Grid.vertex I s t j
  have cost := (h.step_holds v.distances s x y).mono v.distances
  have award := h.single v.rewards y
  have rate := roundUp_eq cost d v.scale
  have test := cost.le (f.mono v.distances)
  have ok := h.compare_step v.key s x y
  simp only [proposal,h.locate,optionArc,Grid.legal,Bool.and_eq_true,decide_eq_true_eq]
  change Paired _ (if (compareStep T k n s x y).out = true ∧
      (atMost (n+1) (step T k n s x y).out p).out = true then _ else _) _
  simp only [ok,test,x,y]
  split
  · exact .cons ⟨rfl,rfl,rate,rfl,award.rep,award.size⟩ .nil
  · exact .nil

def proposalCost (k w d : Nat) :=
  (readCost k+readCost k+lessCost (w+1)+4) + stepCost k w + (lessCost (w+1)+2) +
  (k*collectStep k+1) + (d*roundRate w+1) + 16*(k+1)

theorem Data.proposal_work (h : Data k T I B) (n m : Nat) (s t : V) (p q : Fraction)
    (i j : Nat) :
    (proposal T k n m s t p q i j).work ≤ proposalCost k n m := by
  let x := Binary.locate T s t i
  let y := Binary.locate T s t j
  have d := h.dist_work s x
  have c := h.dist_work s y
  have u := h.step_work n s x y
  have v := h.single_work y
  have r := roundUp_work n (step T k n s x y).out q m
  simp only [proposal,proposalCost,compareStep,atMost,less_work]
  dsimp only [x,y] at d c u v r
  omega

end Orienteering.Binary
