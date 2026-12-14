import Orienteering.BinaryDirectRows

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}

variable {s₀ t₀ : V}


def direct (T : Tables V) (k w N : Nat) (s t : V) (p : Fraction) :=
  let u := tick w N p
  let arcs := boardArcs T k w N s t p u.out
  let v := copies arcs.out N
  let d := equal (w+1) p zero
  let score := single T k s
  let z : Board V := ⟨N,if d.out then 0 else Program.columns N,score.out,v.out⟩
  (⟨z,u.work+arcs.work+v.work+d.work+score.work+16*(Program.columns N+N+2)⟩ : Eval _)

def directCost (k w N : Nat) :=
  tickCost w + directArcCost k w N + (N*copyRate N ((N+1)*(N+1))+1) +
  cost (w+1) + (k*collectStep k+1) + 16*(Program.columns N+N+2)

theorem Data.direct_spec (h : Data k T I B) (s t : V)
    (v : Ready k n (Grid.size I)) (f : Holds (radiusBits k) p R) :
    let N := Grid.size I
    let z := direct T k n N s t p
    Copy n z.out (Grid.build I s t R) ∧ z.work ≤ directCost k n N := by
  let N := Grid.size I
  have a := tick_holds f (Nat.le_trans (Nat.le_add_left ..) v.scale)
  obtain ⟨arcs,r,l⟩ := h.board_arcs s t v f a
  have u := copies_match arcs N
  have z := (copies_bound (Nat.le_trans (Nat.le_of_eq arcs.length) l) (Nat.le_refl N)).2
  have decideEq := (f.mono v.distances).eq (Holds.zero n)
  constructor
  · simp only [direct,decideEq,Grid.build]
    exact ⟨rfl,rfl,(h.single v.rewards s).rep,u⟩
  · have e : (equal (n+1) p zero).work ≤ cost (n+1) := Rel.work .eq _ _ _
    have b := Nat.add_le_add (Nat.add_le_add (tick_work n N p) r) z
    simp only [direct]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add b e) (h.single_work s)) _

end Orienteering.Binary
