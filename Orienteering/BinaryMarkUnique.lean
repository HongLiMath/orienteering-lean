import Orienteering.BinaryMarkOptionsPoly

namespace Orienteering.Binary

namespace Marks
open Bits Growth Geometry Discount
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k b j c l m w n i h t N : Nat} {V : Type} [DecidableEq V]
    {I J : Instance V} {T U : Tables V} {B R η L g lam : Rat} {p q a : Fraction}
    {xs ys zs pins flags : List V} {A : V → Bool} {orig u v z : V}
    {H K es qs : List (V × V)} {e : V × V} {Z : Zone V} {d : Landmark.Settings V}
open Flow (Charge Matches)
variable {z₀ : Input V} {bs : List (Discount.Block V)} {ss : List (Charge V)}
    {r : Charge V} {s : Discount.Block V} {ps : List (V × V)}
variable {ts us vs : List (Trip V)} {log : List (Landmark.Entry V)}
    {fs : List (Frame V)} {f : Landmark.Proposal V} {ans : Landmark.Result V}

omit [DecidableEq V] in
theorem unique_words (d : xs.Nodup) (j : Nat) : (words xs j).Nodup := by
  induction j with
  | zero => simp [words]
  | succ j ih =>
    rw [words,List.nodup_cons]
    refine ⟨by simp, List.pairwise_flatMap.mpr ⟨?_,?_⟩⟩
    · intro a _
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun {_ _} e => by simpa using e) ih
    apply List.Pairwise.imp _ d
    intro a b ne x h y g
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp g
    intro e
    exact ne (List.cons.inj e).1

/-- Matching a label in a concatenation of rows.  A label occurs at
most once.  No uniqueness is required of the data in a row. -/
theorem match_one {X Y : Type} [DecidableEq X] (r : X → List Y) (x : X)
    {ls : List X} (d : ls.Nodup) :
    (ls.flatMap fun z => (r z).map (fun t => (z,t))).filterMap
      (fun a => if a.1 = x then some a.2 else none) =
    if x ∈ ls then r x else [] := by
  induction ls with
  | nil => simp
  | cons z ls ih =>
    obtain ⟨s,a⟩ := List.nodup_cons.mp d
    rw [List.flatMap_cons,List.filterMap_append,ih a]
    by_cases e : z = x
    · subst z
      simp [List.filterMap_map,Function.comp_def,s]
    simp [List.filterMap_map,Function.comp_def,e,Ne.symm e]

theorem single_row (I : Instance V) (A : V → Bool) (lam R : Rat) (u v : V)
    (len : ys.length ≤ 2*j+1) (N : Nat) :
    let r := Landmark.base I A lam u R
    Landmark.rowsAt I A lam R u v ys N j =
      if Landmark.allowed (Landmark.localize I r u R) u v ys
      then atMarks I r u v ys R N else [] := by
  intro r
  have e := word_mem I.vertices ys (2*j+1) I.complete len
  have nd : (Landmark.guesses I (Landmark.localize I r u R) u v j).Nodup :=
    List.Pairwise.filter _ (unique_words I.once (2*j+1))
  have t := match_one (fun l => atMarks I r u v l R N) ys nd
  rw [Landmark.rowsAt,Landmark.menu,Landmark.solve,List.flatMap_map]
  refine t.trans ?_
  simp only [Landmark.guesses,List.mem_filter,Refine.landmarks,e,true_and]

end Marks

end Orienteering.Binary
