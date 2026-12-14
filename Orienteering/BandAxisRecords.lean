import Orienteering.BandAxisFour

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Calibration
open Carve RouteTable Subdivision
variable {b : V} {R R' γ ε fee : Rat} {c : Parameters} {k k' : Nat}
  {edges marked : Pairs (Node V m)} {parts : List (Part (Node V m))}
  {area : Area I a R} {lo hi : Strip.State V} {o : List V}

open Series.Landmarks
open Carve.Band.Boundary
variable {s : Choice} {j : Mode} {pos : 0 < R}

open Program.Parallel
variable {net : Mode → Program.Network V} {N : Program.Network V} {q₀ ref cost₀ : Rat}


theorem records (s : Choice) (I : Instance V) :
    Program.Records I (builder s I) (Grid.size I) := by
  intro a b ne o nd back R rad
  have pos := (Grid.Maximum.guessed I rad).2
  rw [builder,dif_pos pos]
  have left : ∃ L, Program.Parallel.Ends I a b
      (networks I (settingFor breadth (level s)) a b R) L := by
    rw [networks,if_pos pos]
    exact ⟨_,Program.Parallel.book ..⟩
  have right : ∀ j, ∃ L, Program.Parallel.Ends I a b (lane s I a b pos j) L := by
    intro j
    unfold lane
    exact ⟨_,Program.Parallel.book ..⟩
  refine merge_four (n := Grid.size I) (q₀ := reward I a b o) (ref := excess I a b o)
    (cost₀ := Grid.connectors I a R a b o) (R := R) left right ?_
  rcases samples_or_records breadth (level s) nd rad with light | covered
  · obtain ⟨j,area,mark,serve⟩ := pick_mode (s := s) pos light rad b
    exact .inr ⟨j,serve.record mark (slack_nn (valid s j pos)) nd rad⟩
  exact .inl covered.2

def algorithm (I : Instance V) (a b : V) (B : Rat) :=
  Program.solve I (builder choice I) (Grid.size I) a b B

theorem performance (I : Instance V)
    (metric : ∀ u v, u ≠ v → 0 < I.d u v) (a b : V) (B : Rat) (hb : I.d a b ≤ B) :
    length I a b (algorithm I a b B) ≤ B ∧
    optimum I a b B ≤ 2*reward I a b (algorithm I a b B) :=
  Program.main_of_records I _ _ metric (Nat.le_refl _)
    (records choice I) a b B hb

end Calibration

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
