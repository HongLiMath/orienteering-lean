import Orienteering.GapCarve

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

namespace Gap
open Growth.Completion Growth.Param Prune Euler
variable {a b u v : V} {e : V × V} {xs ys : List V} {D : Region V}


/-- The low and high sides include the two contact bands. Outside a
truncated window an exterior endpoint can instead be a singleton. -/
structure Slot (V : Type) where
  l : V
  r : V
  low : V → Bool
  high : V → Bool

variable {g : Slot V} {H : Pairs V}

def usable (g : Slot V) (e : V × V) :=
  !((g.low e.1 && g.low e.2) || (g.high e.1 && g.high e.2))

def part (g : Slot V) (es : Pairs V) := es.filter (usable g)
def restOf (g : Slot V) (es : Pairs V) := es.filter (fun e => !usable g e)

def Crossing (I : Instance V) (g : Slot V) (es : Pairs V) :=
  ∃ u v, g.low u ∧ g.high v ∧ Link I (part g es) u v

omit [DecidableEq V] in
theorem reversed (g : Slot V) (u v : V) : usable g (u,v) = usable g (v,u) := by
  simp only [usable,Bool.and_comm]

/-- In the graph of usable occurrences, take the union of components
meeting the low side. If this union misses the high side then no edge,
including any virtual edge, can leave it. -/
theorem crossing (path : Link I (H ++ es) g.l g.r) (left : g.low g.l) (right : g.high g.r)
    (virtual : ∀ e ∈ H, ¬ usable g e) : Crossing I g es := by
  let B : Region V := fun v => ∃ u, g.low u ∧ Link I (part g es) u v
  apply Classical.byContradiction
  intro fail
  have hi (v : V) (h : g.high v) : ¬ B v := by
    rintro ⟨u,a,b⟩
    exact fail ⟨u,v,a,h,b⟩
  obtain ⟨u,v,bu,bv,e⟩ := cut path (D := B) ⟨_,left,rfl⟩ (hi _ right)
  have lv : ¬ g.low v := fun k => bv ⟨v,k,rfl⟩
  have hu : ¬ g.high u := fun k => hi _ k bu
  have ok : usable g (u,v) := by simp [usable,lv,hu]
  have join (d : V × V) (m : d ∈ H ++ es) (good : usable g d) :
      Link I (part g es) d.1 d.2 := by
    rcases List.mem_append.mp m with virt | real
    · exact False.elim (virtual _ virt good)
    exact at_edge I (List.mem_filter.mpr ⟨real,good⟩)
  have uv : Link I (part g es) u v := by
    rcases e with m | m
    · exact join _ m ok
    exact (join _ m (by rw [reversed]; exact ok)).symm
  obtain ⟨w,l,conn⟩ := bu
  exact bv ⟨w,l,conn.trans uv⟩

def test (I : Instance V) (g : Slot V) (es : Pairs V) (e : V × V) :=
  g.low e.1 && g.high e.2 && decide (Link I (part g es) e.1 e.2)

def pair (I : Instance V) (g : Slot V) (es : Pairs V) :=
  ((I.vertices.flatMap fun u => I.vertices.map fun v => (u,v)).find? (test I g es)).getD (g.l,g.r)

theorem pair_ok (c : Crossing I g es) :
    let e := pair I g es
    g.low e.1 ∧ g.high e.2 ∧ Link I (part g es) e.1 e.2 := by
  unfold pair
  cases eq : (I.vertices.flatMap fun u => I.vertices.map fun v => (u,v)).find? (test I g es) with
  | none =>
    obtain ⟨u,v,a,b,k⟩ := c
    have m : (u,v) ∈ I.vertices.flatMap (fun u => I.vertices.map fun v => (u,v)) :=
      List.mem_flatMap.mpr ⟨u,I.complete _,List.mem_map.mpr ⟨v,I.complete _,rfl⟩⟩
    exact False.elim (List.find?_eq_none.mp eq _ m (by simp [test,a,b]; exact k))
  | some e =>
    have ok : test I g es e := List.find?_some eq
    simpa [test,and_assoc] using ok


end Gap

end Orienteering.Discount
