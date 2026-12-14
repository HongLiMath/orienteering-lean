import Orienteering.BandAxisMoveCap

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Evaluation
open Poly
variable {A : V → Bool} {l r lam : Rat} {p q k h : Nat} {ps : List (Part V)}
  {ts us rs : List (Trip V)} {w : Guess V} {c : Parameters} {cfg : Scheme V}
  {b : Completion.Plan V} {e : DP.Arc V} {ms ns : Moves V}

variable {sol alt : Group V → List (Trip V)} {rng : Group V → V}
  {jobs : List (Group V)} {Q J T : Nat} {xs ys : List V}


def maxWalk (N Q T small large cuts pieces : Nat) :=
  Payload.capAt cuts pieces N (outputCap N Q T small large)

theorem combined_walk (lo : 0 ≤ l) (ord : l ≤ r)
    (mem : e ∈ combined I A b cfg l r η limit m n p d) :
    e.emit.length ≤ maxWalk I.vertices.length d.units d.transitions.length
      cfg.small cfg.large b.n b.gaps.length := by
  have last := Rat.le_trans lo ord
  simp only [combined,List.mem_append] at mem
  rcases mem with ((u|u)|u)|u
  · obtain ⟨ts,t,h⟩ := List.mem_flatMap.mp u
    exact Nat.le_trans (Payload.ordinary lo h) (Payload.mono_cap _ _ _
      (Nat.le_trans (with_pool t limit n p d) (Nat.le_add_right ..)))
  · obtain ⟨ts,t,h⟩ := List.mem_flatMap.mp u
    exact Nat.le_trans (Payload.ordinary last h) (Payload.mono_cap _ _ _
      (Nat.le_trans (with_pool t limit n p d) (Nat.le_add_right ..)))
  · have h := (all_sizes I A b.x r l limit n p d).1
    exact Payload.menu (b := b) lo ord (Payload.mono
      (changing I A b.x l r limit n p d) (Nat.le_trans (Nat.le_add_right ..)
        (Nat.le_add_right ..))) (H := runPaths I A r limit n p d)
      (by unfold outputCap editCap pathCap; omega) u
  obtain ⟨ts,t,z⟩ := List.mem_flatMap.mp u
  obtain ⟨us,f,z⟩ := List.mem_flatMap.mp z
  obtain ⟨rs,w,z⟩ := List.mem_flatMap.mp z
  have edits := Payload.augmented rs (edit_size t f b.x limit n p d)
  have cap := Payload.mono edits (Nat.add_le_add_left (bank_length w).2 _)
  exact Payload.menu (b := b) lo ord cap (H := endpoint I A r limit n p d us)
    (Nat.le_trans (with_pool f limit n p d) (Nat.le_add_right ..)) z

theorem whole_walk (mem : e ∈ whole I A b cfg η limit m n p js d) :
    e.emit.length ≤ maxWalk I.vertices.length d.units d.transitions.length
      cfg.small cfg.large b.n b.gaps.length := by
  obtain ⟨⟨l,r⟩,hit,h⟩ := List.mem_flatMap.mp mem
  have cut := ordered_gap (top_nonnegative limit js) (neighbor_pair.mp hit)
  exact combined_walk cut.low cut.order h

theorem walk_poly {f g u v : Nat → Nat} (a : Poly f) (b : Poly g) (h : Poly u) (j : Poly v)
    (small large : Nat) :
    Poly fun N => maxWalk N (f N) (g N) small large (u N) (v N) := by
  have paths := ((a.times input).plus ((constant 2).times a)).plus b
  have span := ((constant 2).times input).plus (constant 4)
  have edit := ((constant 2).times paths).plus ((constant small).times span)
  have last := edit.plus ((constant large).times span)
  have endp := last.plus ((constant 6).times input)
  have links := (endp.plus endp).plus (constant 1)
  exact ((constant 2).times ((last.plus (links.times (h.plus (constant 2)))).plus
    ((constant 2).times j))).plus (constant 1)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
