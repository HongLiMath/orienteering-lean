import Orienteering.BinaryDirectArc

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}

variable {s₀ t₀ : V}


theorem option_row (I : Instance V) (s t : V) (R : Rat) (i : Nat) (js : List Nat) :
    js.flatMap (optionArc I s t R i) =
    (js.filter (Grid.legal I s t R i)).map (Grid.arc I s t R i) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.flatMap_cons,ih,List.filter_cons,optionArc]
    split <;> simp

def rowCost (k w N : Nat) := manyCost (N+1) (proposalCost k w (Program.columns N)) 1

def boardArcs (T : Tables V) (k w N : Nat) (s t : V) (p q : Fraction) :=
  let us := List.range (N+1)
  many (fun i => many (proposal T k w (Program.columns N) s t p q i) us) us

def directArcCost (k w N : Nat) := manyCost (N+1) (rowCost k w N) (N+1)

theorem Data.board_arcs (h : Data k T I B) (s t : V)
    (v : Ready k n (Grid.size I)) (f : Holds (radiusBits k) p R)
    (d : Holds (tickBits (Grid.size I) (radiusBits k)) q (Grid.unit I R)) :
    let N := Grid.size I
    let z := boardArcs T k n N s t p q
    Paired (Edge n) z.out (Grid.arcs I s t R) ∧
      z.work ≤ directArcCost k n N ∧ (Grid.arcs I s t R).length ≤ (N+1)*(N+1) := by
  let N := Grid.size I
  let us := List.range (N+1)
  have len : us.length = N+1 := List.length_range
  let F := fun i => many (proposal T k n (Grid.cap I) s t p q i) us
  let G := fun i => (us.filter (Grid.legal I s t R i)).map (Grid.arc I s t R i)
  have rows : ∀ i ∈ us, Paired (Edge n) (F i).out (G i) ∧
      (F i).work ≤ rowCost k n N ∧ (G i).length ≤ N+1 := by
    intro i _
    have a : ∀ j ∈ us, Paired (Edge n) (proposal T k n (Grid.cap I) s t p q i j).out
        (optionArc I s t R i j) ∧ (proposal T k n (Grid.cap I) s t p q i j).work ≤
        proposalCost k n (Grid.cap I) ∧ (optionArc I s t R i j).length ≤ 1 := by
      intro j _
      exact ⟨h.proposal_correct s t i j v f d,h.proposal_work ..,
        by unfold optionArc; split <;> simp⟩
    have u := many_spec a
    rw [len,Nat.mul_one,option_row] at u
    exact u
  have b := many_spec rows
  rw [len] at b
  exact b

end Orienteering.Binary
