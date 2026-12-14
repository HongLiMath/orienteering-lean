import Orienteering.BandComponents
import Orienteering.BandSourceClaim

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

/-- A mark may be represented by any other marked vertex in its
component. Different rows can use different representatives. -/
def Covers (J : Instance V) (A : V → Bool) (H : List (V × V)) (vs : List V) :=
  ∀ z, A z → ∃ w ∈ vs, A w ∧ (seed J H).name z = (seed J H).name w

theorem Covers.paths (p : Covers J (mark x y x y ds) (arcs ts) vs)
    (pair : Paired ds ts) : Anchored J (mark x y x y ds) (arcs ts) vs := by
  intro z used
  obtain ⟨u,_,f,e⟩ := anchored_flow J x y x y pair _ used
  obtain ⟨w,m,t,d⟩ := p u f
  exact ⟨_,m,t,e.trans d⟩

theorem cover_roots (J : Instance V) (pair : Paired (requests x y qs) ts) :
    let ds := requests x y qs
    Covers J (mark x y x y ds) (arcs ts) (roots J (arcs ts) (ds.map Prod.fst)) := by
  intro ds z pin
  rcases terminal_use J pair pin with mem|arc
  · exact ⟨_,mem,pin,rfl⟩
  exact anchored_roots J x y pair _ arc

theorem Covers.charge (p : Covers J A (arcs ts) vs) (pin : A z) (yes : b.mask z) :
    1 ≤ met (members vs) (accepts b.mask) + unit (arcs ts) vs (accepts b.mask) := by
  obtain ⟨w,m,_,e⟩ := p z pin
  apply source_or_unit
  by_cases eq : z = w
  · exact .inr ⟨z,eq.symm ▸ m,yes⟩
  exact .inl (Landmark.touch_iff.mpr ⟨z,Virtual.incident e eq,yes⟩)

theorem component_of_source (J : Instance V) (pair : Paired (requests x y qs) ts)
    (u : V) (hit : u ∈ (requests x y qs).map Prod.fst)
    (apart : (seed J (arcs ts)).name u ≠ (seed J (arcs ts)).name x) :
    let name := (seed J (arcs ts)).name
    (∃ e ∈ qs, name e.2 = name u) ∧ (∃ e ∈ qs, name e.1 = name u) := by
  intro name
  have pos : 0 < ((requests x y qs).map Prod.fst |>.map name).count (name u) :=
    List.count_pos_iff.mpr (List.mem_map.mpr ⟨_,hit,rfl⟩)
  rw [(request_counts name x y qs (name u)).1,if_neg (fun h => apart (eq_of_beq h).symm)] at pos
  have m : name u ∈ (qs.map Prod.snd).map name := List.count_pos_iff.mp (by omega)
  have t := (components J pair).2.subset m
  rw [List.map_map] at t m
  exact ⟨List.mem_map.mp m,List.mem_map.mp t⟩

end Whole

end Orienteering.Discount.Carve.Band.Boundary
