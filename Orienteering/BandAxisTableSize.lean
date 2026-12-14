import Orienteering.BandAxisWholeRoute

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace RouteTable
open Program
variable {N : Program.Network V} {L : DP.Labels V} {i j t₁ t₂ : Nat} {b : V}
  {e : DP.Arc V} {l : DP.Labels V} {ss : List (DP.Slot V)}
  {arcs : List (DP.Arc V)} {P : DP.Graph V} {entry : DP.Entry V} {R h : Rat}

variable {D : DP.Labels (Node V m)} {net : Program.Network (Node V m)}
  {menu : List (DP.Slot (Node V m))} {chosen : List (DP.Arc (Node V m))}
  {cols : List (Column (Node V m))} {ref fee price₁ price₂ : Rat}
  {book : Book (Node V m)} {lo hi : Strip.State V}

variable {q q' w w' price price' ref' fee' : Rat} {p : Nat}
  {arc : DP.Arc V} {menu₁ menu₂ : List (DP.Slot V)}

variable {c : Parameters} {g β ρ : Rat} {nn : 0 ≤ β} {d₀ : Draft V}
  {o : List V} {BK : Book V}

variable {d' : Draft (Node V m)} {ε save : Rat}

variable {cs ds : List (Column (Node V m))} {save' : Rat} {xs ys : List V}


def steps (I : Instance V) (m : Nat) := width I m * Grid.size I

omit [DecidableEq V] in
theorem steps_bound (I : Instance V) (m : Nat) :
    width I m ≤ steps I m ∧ 6*Grid.size I ≤ steps I m ∧ Grid.size I ≤ steps I m ∧
    0 < steps I m := by
  have positive : 0 < Grid.size I := Nat.succ_pos _
  have u : 6*Grid.size I ≤ steps I m :=
    Nat.mul_le_mul_right _ (by unfold width; omega)
  exact ⟨Nat.le_mul_of_pos_right _ positive,u,by omega,by omega⟩

/- After taking out the long connectors, no single edge can use
more than six radii of excess. -/
omit [DecidableEq V] in
theorem residual_bound (pos : 0 ≤ R) (lim : Strip.Limited I a R vs) :
    Strip.along (Grid.step I a) vs - Strip.along (Grid.fee I a R) vs ≤
      (vs.length:Rat)*(6*R) := by
  induction vs with
  | nil => simp only [Strip.along,List.length_nil]; grind
  | cons x vs ih =>
    cases vs with
    | nil => simp only [Strip.along,List.length_cons,List.length_nil]; grind
    | cons y ys =>
      have le := ih (Strip.limit_right (xs := [x]) lim)
      have up := Grid.step_dichotomy I (a := a) (x := x) (y := y) pos
        (lim _ (by simp [Grid.pairs]))
      have nn := Grid.fee_nonneg I a R x y
      rw [Strip.along,Strip.along,List.length_cons,Rat.natCast_add]
      grind

omit [DecidableEq V] in
theorem table_fits (pos : 0 ≤ R) (lim : Strip.Limited I a R vs)
    (count : vs.length ≤ Grid.size I) (bound : 6*Grid.size I ≤ n) (pn : 0 < n) :
    Program.reserve (Strip.along (Grid.step I a) vs) (Strip.along (Grid.fee I a R) vs) R -
      Strip.along (Grid.fee I a R) vs ≤ Program.limit n R := by
  have small := residual_bound pos lim
  have cnt : 6*vs.length ≤ n := Nat.le_trans (Nat.mul_le_mul_left _ count) bound
  have c := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr cnt) pos
  rw [Rat.natCast_mul] at c
  have eq : Program.limit n R = 2*((n:Rat)*R) := by
    unfold Program.limit Program.columns
    rw [Rat.natCast_mul,Rat.natCast_mul]
    conv => rhs; rw [← (tick_spec pn pos).2]
    grind
  have quarter : 4*(R/4) = R := by rw [Rat.mul_comm]; exact Rat.div_mul_cancel (by decide)
  rw [eq,Program.reserve]
  grind

omit [DecidableEq V] in
theorem waste (pn : 0 < n) (pos : 0 ≤ R) (cnt : K ≤ 2*n) :
    (K:Rat)*tick n R ≤ 2*((Grid.size I:Rat)*Grid.unit I R) := by
  obtain ⟨nn,eq⟩ := tick_spec pn pos
  have t := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr cnt) nn
  rw [Rat.natCast_mul] at t
  have r := Grid.unit_eq I R
  grind

end RouteTable

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
