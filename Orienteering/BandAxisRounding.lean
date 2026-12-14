import Orienteering.BandAxisNewValue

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


theorem final_row (lab : Labelled I a b P L) (zero : P.initial = 0)
    (run : Run P P.edges entry) (endAt : entry.node = P.sink)
    (fit : entry.cost + (entry.steps:Rat)*P.unit ≤ (P.cap:Rat)*P.unit) :
    ∃ q ∈ sinkRows P, entry.credit ≤
        value I (Loops.fresh L 0 P.sink (route a b q.path)) ∧
      excess I a b q.path ≤ entry.cost + (entry.steps:Rat)*P.unit := by
  obtain ⟨_,up,z⟩ := rounded_run P run lab.rounding
  have cap : entry.units ≤ P.cap := by
    by_cases empty : P.unit = 0
    · rw [z empty]; exact Nat.zero_le _
    have pos : 0 < P.unit := by have := lab.scale; grind
    apply Nat.le_of_not_lt
    intro big
    have h := Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr big) pos
    exact Rat.not_le.mpr h (Rat.le_trans up fit)
  obtain ⟨q,m,path,last,units,w⟩ := sink_complete P lab.nodes run endAt cap
  have gain := (run_visit lab zero path (List.Subset.refl _)).2
  rw [visited,last,lab.last] at gain
  have c := ((Labelled.sound I lab).realization q path last).2
  have d := (rounded_run P path lab.rounding).1
  rw [units] at d
  exact ⟨q,m,Rat.le_trans w gain,Rat.le_trans c (Rat.le_trans d up)⟩

theorem complete (ok : Program.Valid I a b N L)
    (joins : Program.Joins N 0 N.sink ss) (sel : DP.Selection ss arcs)
    (pn : 0 < n) (pos : 0 ≤ h) (steps : ss.length ≤ 2*n)
    (fit : DP.cost arcs + (ss.length:Rat)*tick n h ≤ Program.limit n h) :
    ∃ q ∈ sinkRows (compile N n h), DP.score arcs ≤
        value I (Loops.fresh L 0 N.sink (route a b q.path)) ∧
      excess I a b q.path ≤ DP.cost arcs + (ss.length:Rat)*tick n h := by
  have lab := ok.compile I pn pos
  have zero : (compile N n h).initial = 0 := rfl
  have nn := Rat.mul_nonneg (Rat.natCast_nonneg (a := ss.length)) (tick_spec pn pos).1
  obtain ⟨p,run,dest,cnt,credit,cost⟩ := joins.run (n := n) (h := h) sel (ok.nonneg I)
    (by grind) _ _ _ steps (Run.init (g := compile N n h)) rfl
  rw [List.append_nil] at run
  simp only [DP.start,zero,Rat.zero_add,Nat.zero_add] at cnt credit cost
  obtain ⟨q,m,w,len⟩ := final_row lab zero run dest
    (by rw [cost,cnt]; exact fit)
  rw [credit] at w
  rw [cost,cnt] at len
  exact ⟨q,m,w,len⟩

end RouteTable

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
