import Orienteering.BandAxisShift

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


def visited (a : V) (L : DP.Labels V) (p : DP.Entry V) :=
  Loops.fresh L 0 p.node (route a (L.vertex p.node) p.path)

theorem push_visit (a : V) (p : DP.Entry V)
    (data : ArcData I L a e zs us)
    (src : p.node = e.src) (old : L.past 0 ⊆ L.past p.node)
    (val : p.credit ≤ value I (visited a L p)) :
    L.past 0 ⊆ L.past (DP.push p e).node ∧
    (DP.push p e).credit ≤ value I (visited a L (DP.push p e)) := by
  have step : L.past p.node ⊆ L.past e.dst := by rw [src]; exact data.keep
  have left : visited a L p ⊆ visited a L (DP.push p e) := by
    intro v m
    obtain ⟨m,h,k⟩ := fresh_mem.mp m
    apply fresh_mem.mpr
    refine ⟨?_,h,step k⟩
    simp only [route,DP.push,data.path,List.mem_cons,List.mem_append,src] at m ⊢
    grind
  have right : us ⊆ visited a L (DP.push p e) := by
    intro v m
    apply fresh_mem.mpr
    have h := data.visit m
    have ne : v ∉ L.past p.node := by rw [src]; exact data.fresh v m
    refine ⟨?_,fun k => ne (old k),data.assign m⟩
    simp only [route,DP.push,data.path,List.mem_cons,List.mem_append] at h ⊢
    grind
  have separate (v) (mv : v ∈ visited a L p) (m : v ∈ us) : False :=
    data.fresh v m (src ▸ (fresh_mem.mp mv).2.2)
  have sum := disjoint_credit I left right separate
  have price := data.credit
  exact ⟨List.Subset.trans old step,show p.credit + e.credit ≤ _ by grind⟩

theorem run_visit (lab : Labelled I a b P L) (zero : P.initial = 0)
    (hr : Run P arcs entry) (sub : arcs ⊆ P.edges) :
    L.past 0 ⊆ L.past entry.node ∧ entry.credit ≤ value I (visited a L entry) := by
  induction hr with
  | init =>
    refine ⟨List.Subset.refl _,?_⟩
    change P.initial ≤ _
    rw [zero]
    exact Program.value_nonneg I _
  | skip _ _ ih => exact ih (fun _ m => sub (.tail _ m))
  | @take es p e _ src ih =>
    obtain ⟨tail,paid,data⟩ := lab.arcs e (sub (.head _))
    obtain ⟨past,val⟩ := ih (fun _ m => sub (.tail _ m))
    exact push_visit a p data src past val

end RouteTable

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
