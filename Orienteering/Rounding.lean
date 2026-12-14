import Orienteering.Table

namespace Orienteering.DP
variable {V : Type}

theorem table_size (g : Graph V) (es : List (Arc V)) :
    (table g es).length ≤ (g.sink + 1) * (g.cap + 1) := by
  cases es with
  | nil =>
    simp only [table, List.length_cons, List.length_nil]
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  | cons e es =>
    apply Nat.le_trans (List.length_filterMap_le _ (keys g))
    unfold keys
    have h : ∀ v ∈ List.range (g.sink + 1),
        ((List.range (g.cap + 1)).map (fun j => (v, j))).length ≤ g.cap + 1 :=
      by simp
    simpa only [List.length_range] using flat_bound
      (f := fun v => (List.range (g.cap + 1)).map (fun j => (v,j))) h

def sinkRows (g : Graph V) : List (Entry V) :=
  let rows := table g g.edges
  (List.range (g.cap + 1)).filterMap fun j => choose (g.sink,j) rows

theorem sink_size (g : Graph V) : (sinkRows g).length ≤ g.cap + 1 := by
  apply Nat.le_trans (List.length_filterMap_le _ (List.range (g.cap + 1)))
  simp

theorem sink_complete (g : Graph V) (hn : ∀ e ∈ g.edges, e.dst ≤ g.sink)
    {p : Entry V} (hr : Run g g.edges p) (he : p.node = g.sink) (hc : p.units ≤ g.cap) :
    ∃ v ∈ sinkRows g, Run g g.edges v ∧ v.node = g.sink ∧
      v.units = p.units ∧ p.credit ≤ v.credit := by
  obtain ⟨q,hq,hqn,hqc,hqw⟩ := table_complete g hr hn hc
  have hk : key q = (g.sink, p.units) := Prod.ext (hqn.trans he) hqc
  obtain ⟨v, hv, hw⟩ := choose_complete _ _ q hq hk
  obtain ⟨hm, hkey⟩ := choose_sound _ _ _ hv
  exact ⟨v, List.mem_filterMap.mpr
    ⟨p.units, List.mem_range.mpr (Nat.lt_succ_of_le hc), hv⟩,
    table_sound _ _ _ hm, congrArg Prod.fst hkey, congrArg Prod.snd hkey, Rat.le_trans hqw hw⟩

/-- The zero scale is used only for zero-cost arcs, in column zero. -/
def RoundOK (μ : Rat) (e : Arc V) : Prop :=
  e.cost ≤ (e.units : Rat) * μ ∧ (e.units : Rat) * μ ≤ e.cost + μ ∧
  (μ = 0 → e.units = 0)

theorem rounded_run (g : Graph V) {p : Entry V} {es : List (Arc V)}
    (h : Run g es p) (hr : ∀ e ∈ es, RoundOK g.unit e) :
    p.cost ≤ (p.units : Rat) * g.unit ∧
    (p.units : Rat) * g.unit ≤ p.cost + (p.steps : Rat) * g.unit ∧
    (g.unit = 0 → p.units = 0) := by
  induction h with
  | init =>
    simp only [start]
    grind
  | skip _ _ ih => exact ih (List.forall_mem_cons.mp hr).2
  | @take es p e _ _ ih =>
    obtain ⟨hl, hu, hz⟩ := ih (List.forall_mem_cons.mp hr).2
    obtain ⟨el, eu, ez⟩ := (List.forall_mem_cons.mp hr).1
    simp only [push, Rat.natCast_add, Rat.add_mul]
    refine ⟨by grind, by grind, ?_⟩
    intro h0
    rw [hz h0, ez h0]

variable (I : Instance V) [DecidableEq V]

/-- These are obligations of the graph constructor. In particular a table
credit must not count the same vertex in two distinct intervals. -/
structure Sound (a b : V) (g : Graph V) : Prop where
  nodes : ∀ e ∈ g.edges, e.dst ≤ g.sink
  scale : 0 ≤ g.unit
  rounding : ∀ e ∈ g.edges, RoundOK g.unit e
  realization : ∀ p, Run g g.edges p → p.node = g.sink →
    p.credit ≤ reward I a b p.path ∧ excess I a b p.path ≤ p.cost

/-- The returned walks have no repeated internal vertices. -/
def listed (a b : V) (g : Graph V) : List (List V) :=
  (sinkRows g).map (fun p => tidy a b p.path)

/-- One run with a sufficient rounding margin supplies one list entry
with both guarantees. There is no call to the reference optimum. -/
theorem transfer {a b : V} {g : Graph V} (hs : Sound I a b g) (o : List V)
    (p : Entry V) (hr : Run g g.edges p) (he : p.node = g.sink)
    (hw : reward I a b o ≤ p.credit)
    (margin : p.cost + (p.steps : Rat) * g.unit ≤ 2 * excess I a b o)
    (cap : 2 * excess I a b o ≤ (g.cap : Rat) * g.unit) :
    ∃ w ∈ listed a b g, reward I a b o ≤ reward I a b w ∧
      excess I a b w ≤ 2 * excess I a b o := by
  obtain ⟨_, hu, hz⟩ := rounded_run g hr hs.rounding
  have spent := Rat.le_trans hu margin
  have hc : p.units ≤ g.cap := by
    by_cases h0 : g.unit = 0
    · rw [hz h0]; exact Nat.zero_le _
    · have pos : 0 < g.unit := by have := hs.scale; grind
      apply Nat.le_of_not_lt
      intro h
      have lt := Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr h) pos
      exact Rat.not_le.mpr lt (Rat.le_trans spent cap)
  obtain ⟨v, hv, hrun, hend, hprice, hcredit⟩ := sink_complete g hs.nodes hr he hc
  obtain ⟨hval, hlen⟩ := hs.realization v hrun hend
  have bound := (rounded_run g hrun hs.rounding).1
  rw [hprice] at bound
  refine ⟨tidy a b v.path, List.mem_map.mpr ⟨v, hv, rfl⟩,
    Rat.le_trans hw (Rat.le_trans hcredit (Rat.le_trans hval (tidy_reward I a b _))), ?_⟩
  apply Rat.le_trans _ (Rat.le_trans hlen (Rat.le_trans bound spent))
  have := shortcut_length I a b (tidy_sublist a b v.path)
  unfold excess
  grind

end Orienteering.DP
