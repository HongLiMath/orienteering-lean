import Orienteering.BitsCursor

namespace Orienteering.Bits

open Growth Growth.Param

variable {D b k j : Nat} {w v : Range} {u t x y : Rat} {f g : Rat → Rat}

variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {P : Rat → Cursor V} {test : Rat → Bool}

theorem Prefix.elapsed (a : Prefix D b k w P) (m : In w u) {d : Rat → Rat} (h : Affine D b k w d) :
    Prefix D b (k+1) w (fun z => elapsed I (P z) (d z)) := by
  refine ⟨fun x y l r => let g := a.same x y l r; ⟨g.roots,g.live,g.rep,g.fixed⟩,?_,?_,a.time.sub h⟩
  · intro x
    by_cases live : (P u).state.active x
    · apply ((a.age x).add h).congr
      intro z mz
      have yes := ((a.same u z m mz).active x).mp live
      simp [Param.elapsed,age_at,State.increase,yes]
    · apply (a.age x).next.congr
      intro z mz
      have no : ¬(P z).state.active x := fun k => live (((a.same u z m mz).active x).mpr k)
      simp [Param.elapsed,age_at,State.increase,no,Rat.add_zero]
  · intro x
    by_cases test : x ∈ (P u).state.live ∧ (P u).state.fixed x = false
    · apply ((a.cash x).sub h).congr
      intro z mz
      have same := a.same z u mz m
      simp only [Param.elapsed,cash_at,same.live,same.fixed,if_pos test]
    · apply (a.cash x).next.congr
      intro z mz
      have same := a.same z u mz m
      simp only [Param.elapsed,cash_at,same.live,same.fixed,if_neg test]

theorem Prefix.event (a : Prefix D b k w P) (m : In w u) (e : Event V) :
    Prefix D b (k+1) w (fun z => applyEvent I (P z) e) := by
  cases e with
  | deactivate x =>
    refine ⟨?_,fun x => (a.age x).next,fun x => (a.cash x).next,a.time.next⟩
    intro x y hx hy
    have r := a.same x y hx hy
    constructor <;> simp [applyEvent,change,State.retire,r.rep,r.live,r.fixed,r.roots]
  | join x y =>
    refine ⟨?_,fun x => (a.age x).next,?_,a.time.next⟩
    · intro i j hi hj
      have r := a.same i j hi hj
      constructor <;> simp [applyEvent,change,State.merge,r.rep,r.live,r.fixed,r.roots]
    · intro r
      by_cases eq : r = (P u).state.rep x
      · apply ((a.cash ((P u).state.rep x)).add (a.cash ((P u).state.rep y))).congr
        intro z mz
        simp only [applyEvent,change,State.merge,column_eq,(a.same z u mz m).rep,if_pos eq]
      · apply (a.cash r).next.congr
        intro z mz
        simp only [applyEvent,change,State.merge,column_eq,(a.same z u mz m).rep,if_neg eq]

/-- Three levels compute the duration, one advances the clock, and
one pays for the new cash entry when two components merge. -/
theorem Prefix.round (d : Data D b I t) (h : Brackets test w) (a : Prefix D b k w P) :
    let v := refineRange I test w P
    Brackets test v ∧ Within v w ∧ Prefix D b (k+5) v (fun z => tick I (P z)) := by
  let v := refineRange I test w P
  obtain ⟨ok,sub,ordered⟩ := refine_spec I h a.regular
  have reg : Prefix D b k v P := a.restrict sub
  refine ⟨ok,sub,?_⟩
  let u := firstPoint v
  have mu : In v u := (interior ok.lt).1
  have eq (z : Rat) (mz : In v z) :
      next I (P z).state = (selection I (P u)).map (instantiate I (P z)) :=
    selected (reg.same _ _ mu mz) (ordered _ _ mu mz)
  cases chosen : selection I (P u) with
  | none =>
    apply (reg.mono (j := k+5) (by omega)).congr
    intro z m
    simp [tick,eq z m,chosen]
  | some o =>
    by_cases yes : evalTerm I (P u) o.1 ≤ (P u).time
    · have duration := reg.eval d o.1
      have next := ((reg.mono (j := k+3) (by omega)).elapsed (I := I) mu duration).event (I := I) mu o.2
      apply next.congr
      intro z m
      have le : evalTerm I (P z) o.1 ≤ (P z).time := (ordered u z mu m o.1 .clock).mp yes
      simp only [tick,eq z m,chosen,Option.map_some,instantiate,if_pos le]
      rfl
    · apply (reg.mono (j := k+5) (by omega)).congr
      intro z m
      have no : ¬evalTerm I (P z) o.1 ≤ (P z).time := fun bad =>
        yes ((ordered u z mu m o.1 .clock).mpr bad)
      simp only [tick,eq z m,chosen,Option.map_some,instantiate,if_neg no]

end Orienteering.Bits
