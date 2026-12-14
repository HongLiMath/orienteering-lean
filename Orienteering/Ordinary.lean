import Orienteering.Integration

/-! The ordinary pruned tree. The active groups may include several
blocks joined by virtual edges. A group with no active member has to
be a single inactive block. -/
namespace Orienteering.Prune
open DP
variable {V : Type} {T : Hierarchy V} {G : Graph V} {F X : Region V}
    {ac idle : Cells V} {es : Pairs V} {I : Instance V} {lam : Rat}

/-- The active groups need not themselves be blocks in the hierarchy. -/
structure Grouped (T : Hierarchy V) (G : Graph V) (F : Region V)
    (ac idle : Cells V) (es : Pairs V) : Prop where
  nonempty : ac ++ idle ≠ []
  distinct : (ac ++ idle).Nodup
  apart : Apart (ac ++ idle)
  connected : ∀ D ∈ ac ++ idle, Connected G F D
  rules : ∀ D ∈ idle, T.rule D
  edges : NoRepeat es
  crossing : ∀ e ∈ es, Cross G F (ac ++ idle) e
  boundary : ∀ D ∈ idle, Boundary G F es D

theorem ordinary_degree (tree : Forest G F) (stable : Stable T G F)
    (groups : Grouped T G F ac idle es) : mass es ac + 2 ≤ 2 * ac.length := by
  have rank := forest_rank tree groups.nonempty groups.apart groups.connected groups.edges groups.crossing
  have total := mass_le (es := es) groups.distinct groups.apart
  rw [mass_append] at total
  rw [List.length_append] at rank
  have lower : 2*idle.length ≤ mass es idle := by
    apply twice
    intro D d
    apply Nat.le_of_not_lt
    exact fun low => stable (groups.rules D d) ((groups.boundary D d).only low)
  omega

def OrdinaryPeriod (T : Hierarchy V) (G : Graph V) (F : Region V) (t : Period) : Prop :=
  0 ≤ t.duration ∧ ∃ ac idle es, Grouped T G F ac idle es ∧
    t.incidence = mass es ac ∧ 2 * ac.length + t.discount ≤ 2 * t.active + t.allowance

theorem ordinary_integral (tree : Forest G F) (stable : Stable T G F) (ts : List Period)
    (valid : ∀ t ∈ ts, OrdinaryPeriod T G F t) :
    integral Period.incidence ts + 2 * total Period.duration ts + integral Period.discount ts ≤
      2 * integral Period.active ts + integral Period.allowance ts := by
  unfold integral
  induction ts with
  | nil => simp only [total]; grind
  | cons t ts ih =>
    obtain ⟨⟨pos,ac,idle,es,g,inc,n⟩,tail⟩ := List.forall_mem_cons.mp valid
    specialize ih tail
    have := ordinary_degree tree stable g
    have rate : t.incidence + 2 + t.discount ≤ 2*t.active + t.allowance := by omega
    have cost := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr rate) pos
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.add_mul,Rat.mul_assoc] at cost
    simp only [total]
    grind

/-- Here the two units in the degree sum pay for the endpoint blocks.
There is no truncation-chain term and no interpolation surcharge. -/
structure Ordinary (I : Instance V) (T : Hierarchy V) (G : Graph V) (F X : Region V)
    (lam : Rat) (w : Window) (b : Prices V) (e : Arc V) : Prop where
  tree : Forest G F
  stable : Stable T G F
  alloc : Allocation I T X b.rows lam b.rowError
  prior : ∀ z, F z ∨ Covered T F z ∨ (b.rows z = [] ∧ ¬ X z)
  periods : ∀ t ∈ b.periods, OrdinaryPeriod T G F t
  active : integral Period.active b.periods = priceOn I b.rows F
  claimed : b.discount ≤ integral Period.discount b.periods
  edges : b.forest ≤ integral Period.incidence b.periods + b.edgeSlack
  early : integral Period.allowance b.periods + b.edgeSlack ≤ b.groups + b.degreeError
  comparison : Path.Computed I b.rows X w.original b.common b.separating b.slack b.interior
  endpoints : Path.EndTimes I b.rows X b.separating (total Period.duration b.periods) (3*b.tol)
  tolerance : 2*((I.vertices.length : Rat)*b.rowError) + b.degreeError + 6*b.tol ≤ w.tolerance
  credit : e.credit = rewardSet I F
  gaps : e.cost ≤ 2 * b.forest + b.paths - 2 * w.gain + w.winGain + w.boundary
  routing : Transport.Routing I w.winGain w.saving w.alpha b.discount b.paths b.interior

theorem Ordinary.forest {w : Window} {b : Prices V} {e : Arc V}
    (data : Ordinary I T G F X lam w b e) :
    b.forest ≤ w.original + 2 * lam * (e.credit - rewardSet I X) - b.slack -
      b.discount + b.groups + w.tolerance := by
  have degree := ordinary_integral data.tree data.stable _ data.periods
  rw [data.active] at degree
  have pay := ordinary_payment data.alloc data.prior
  have := data.claimed
  have := data.edges
  have := data.early
  have := data.comparison.spec.1
  have := data.comparison.endpoints_paid data.endpoints
  have := data.tolerance
  rw [data.credit,Rat.mul_assoc 2 lam]
  grind

theorem Ordinary.cost {s : Slot V} {w : Window} {b : Prices V} {e : Arc V}
    (data : Ordinary I T G F X lam w b e)
    (quota : s.target = rewardSet I X)
    (baseBound : 2 * (w.original - w.gain) - w.saving + w.alpha +
      2 * b.groups + w.boundary + 2 * w.tolerance ≤ s.base) :
    e.cost ≤ s.base + 4 * lam * (e.credit - s.target) := by
  have forest := data.forest
  rw [← quota] at forest
  exact charge_ordinary forest data.gaps (data.routing.bound I) baseBound data.comparison.spec.2

end Orienteering.Prune
