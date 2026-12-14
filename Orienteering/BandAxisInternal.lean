import Orienteering.BandAxisRounding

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


def rows (I : Instance V) (a : V) (L : DP.Labels V) (N : Program.Network V)
    (i j n : Nat) (h : Rat) :=
  sinkRows (compile (between I a L N i j) n h)

omit [DecidableEq V] in
theorem rows_count (I : Instance V) (a : V) (L : DP.Labels V) (N : Program.Network V)
    (i j n : Nat) (h : Rat) :
    (rows I a L N i j n h).length ≤ Program.columns n + 1 := sink_size _

theorem row_at (ok : Program.Valid I a b N L) (ne : i ≠ j)
    (joins : Program.Joins N i j ss) (sel : DP.Selection ss arcs)
    (pn : 0 < n) (pos : 0 ≤ h) (steps : ss.length ≤ 2*n)
    (fit : DP.cost arcs + (ss.length:Rat)*tick n h ≤ Program.limit n h) :
    ∃ q ∈ rows I a L N i j n h,
      DP.score arcs ≤ value I (Loops.fresh L i j (route (L.vertex i) (L.vertex j) q.path)) ∧
      length I (L.vertex i) (L.vertex j) q.path + I.d a (L.vertex i) - I.d a (L.vertex j) ≤
        DP.cost arcs + (ss.length:Rat)*tick n h := by
  obtain ⟨ms,as,path,s,count,score,cost⟩ := follow_all I a L ne joins sel
  have sn := Orienteering.Grid.step_nonneg I a (L.vertex i) (L.vertex j)
  obtain ⟨q,m,gain,len⟩ := complete (valid ok i j) path s pn pos
      (by rw [count]; exact steps) (by rw [count]; grind)
  rw [score] at gain
  rw [count,excess] at len
  refine ⟨q,m,?_,?_⟩
  · simpa only [Loops.fresh,between,labelsAt,read,show 0 ≠ N.sink+2 by omega,
      if_true,if_false,show N.sink+2 ≠ 0 by omega] using gain
  unfold Orienteering.Grid.step at cost
  grind

theorem fresh_value (I : Instance V) (L : DP.Labels V) (i j : Nat) (vs : List V) :
    value I (Loops.fresh L i j vs) = value (Cuts.muted I (assigned L i j)) vs := by
  suffices ∀ ls, Orienteering.collect I (Loops.fresh L i j vs) ls =
      Orienteering.collect (Cuts.muted I (assigned L i j)) vs ls from this I.vertices
  intro ls
  induction ls with
  | nil => rfl
  | cons v ls ih =>
    rw [Orienteering.collect,Orienteering.collect,ih]
    have eq : v ∈ Loops.fresh L i j vs ↔ v ∈ vs ∧ assigned L i j v = true := by
      rw [fresh_mem,assigned,decide_eq_true_eq]
    have val : (Cuts.muted I (assigned L i j)).w v = if assigned L i j v then I.w v else 0 := rfl
    simp only [eq,val]
    split <;> split <;> grind

end RouteTable

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
