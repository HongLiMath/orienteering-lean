import Orienteering.BandAxisAlternatives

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


omit [DecidableEq V] in
theorem identify {u w : V} (h : route x y o = route u w us) :
    x = u ∧ y = w ∧ o = us := by
  obtain ⟨left,right⟩ := List.cons.inj h
  have eq := congrArg List.reverse right
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons.injEq] at eq
  exact ⟨left,eq.1,List.reverse_inj.mp eq.2⟩

def Success (s : Choice) (I : Instance V) [DecidableEq V] (a b : V)
    (pos : 0 < R) (vs : List V) :=
  ∃ (j : Mode) (area : Area I a R), area.marks vs ∧
    Offers I a b (draft s I a b j pos) (RouteTable.steps I (stepsize s)) R
      (error s R j) area vs

theorem focus_winner (light : AllLight I a R breadth (level s) vs)
    (lim : Strip.Limited I a R vs)
    (sub : List.IsInfix (route x y o) vs) (iso : Isolated I a R vs (route x y o))
    (w : WithinStrip I a R x y o) (ne : j ≠ .regular)
    (win : Wins s I a b j pos x y o) : Success s I a b pos vs := by
  have len : 2 ≤ (route x y o).length := by simp only [route,List.length_cons,List.length_nil,List.length_append]; omega
  let area := focus w.small len
  refine ⟨j,area,sub,?_⟩
  intro lo hi u v os seg _ src dst small ok
  by_cases mem : area.marks (route u v os)
  · obtain ⟨rfl,rfl,rfl⟩ := identify (iso.identify seg small.small mem len)
    exact win area lo hi src dst ok
  exact unmarked (strip_data s pos light lim seg small) j ne mem lo hi src dst ok

/-- With a crowded strip or a full list of windows, use the same
large exterior bound everywhere, and take no windows in other strips.
Otherwise every strip admits the regular scan. -/
theorem pick_mode (pos : 0 < R) (light : AllLight I a R breadth (level s) vs)
    (rad : Grid.Maximum I a (Grid.pairs vs) R) (b : V) : Success s I a b pos vs := by
  apply Classical.byContradiction
  intro fail
  apply fail
  refine ⟨.regular,peakArea I a R,rad.hit,?_⟩
  intro lo hi x y o sub iso src dst w ok
  rcases alternatives (strip_data s pos light rad.bound sub w) b with low | high | dense
  · exact low lo hi src dst ok
  · exact (fail (focus_winner light rad.bound sub iso w (by intro h; cases h) high)).elim
  exact (fail (focus_winner light rad.bound sub iso w (by intro h; cases h) dense)).elim

end Calibration

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
