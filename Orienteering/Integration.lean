import Orienteering.Payment
import Orienteering.Early
import Orienteering.Windows
import Orienteering.Levels

/-! Integrate a finite list of growth periods. The ordinary periods
use the combinatorial degree bound. Early and exceptional periods use
separate allowances, which remain explicit in the hypotheses. -/
namespace Orienteering.Prune
open DP
variable {V : Type} {T : Hierarchy V} {E G : Graph V} {M F S X U : Region V}
    {v : V} {I : Instance V} {rows : V → List (Atom V)} {lam err : Rat}

theorem prior_cover (run : Blocks T G U M)
    (outside : ∀ w, ¬ U w → rows w = [] ∧ ¬ X w) :
    ∀ w, M w ∨ Covered T M w ∨ (rows w = [] ∧ ¬ X w) := by
  intro w
  by_cases mw : M w
  · exact .inl mw
  by_cases uw : U w
  · exact .inr (.inl (run.cover uw mw))
  · exact .inr (.inr (outside w uw))

structure Period where
  duration : Rat
  active : Nat
  chain : Nat
  incidence : Nat
  discount : Nat
  allowance : Nat

/-- The last two rates are zero in an ordinary late period. The
allowance in an early period covers the lost representatives and the
exceptional incidences. -/
def ValidPeriod (T : Hierarchy V) (E G : Graph V) (M F S : Region V)
    (v : V) (t : Period) : Prop :=
  0 ≤ t.duration ∧
    ((∃ ac idle es, Partition T G F ac idle es ∧
      (∀ D ∈ ac ++ idle, Connected E M D) ∧ t.active = ac.length ∧
      t.incidence = mass es ac ∧ t.chain = chainUnit ac v S ∧ t.discount = 0) ∨
    (∃ w ac idle es, EarlyGroups T G F w ac idle es ∧
      t.incidence ≤ mass es ac + 2 ∧ t.chain ≤ 1 ∧
      2 * ac.length + t.discount + 6 ≤ 2 * t.active + t.allowance) ∨
    (∃ n : Nat, t.incidence ≤ 2*n ∧ t.chain ≤ 1 ∧ t.discount ≤ 2*n ∧
      4*n + 2 ≤ t.allowance))

def integral (f : Period → Nat) (ts : List Period) :=
  total (fun t => (f t : Rat) * t.duration) ts

theorem integrated (p : Point T E G M F S v) (ts : List Period)
    (valid : ∀ t ∈ ts, ValidPeriod T E G M F S v t) :
    integral Period.incidence ts + 2 * integral Period.chain ts + integral Period.discount ts ≤
      2 * integral Period.active ts + integral Period.allowance ts := by
  unfold integral
  induction ts with
  | nil => simp only [total]; grind
  | cons t ts ih =>
    obtain ⟨⟨nonneg,kind⟩,tail⟩ := List.forall_mem_cons.mp valid
    specialize ih tail
    have rate : t.incidence + 2 * t.chain + t.discount ≤ 2 * t.active + t.allowance := by
      rcases kind with ⟨ac,idle,es,part,c,a,d,h,b⟩ |
        ⟨w,ac,idle,es,groups,edge,chain,discount⟩ | ⟨n,edge,chain,disc,budget⟩
      · rw [a,d,h,b,Nat.add_zero]
        exact Nat.le_trans (p.degree part c) (Nat.le_add_right _ _)
      · have := early_degree p groups
        omega
      · omega
    have cost := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr rate) nonneg
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.add_mul,Rat.mul_assoc] at cost
    simp only [total]
    grind

structure Window where
  original : Rat
  gain : Rat
  winGain : Rat
  saving : Rat
  boundary : Rat
  alpha : Rat
  tolerance : Rat

/-- Quantities at an individual deletion, in a single reference record.
All permanent rewards are included on both sides. -/
structure Prices (V : Type) where
  rows : V → List (Atom V)
  periods : List Period
  rowError : Rat
  edgeSlack : Rat
  degreeError : Rat
  tol : Rat
  time : Rat
  common : Rat
  separating : Rat
  slack : Rat
  interior : Rat
  discount : Rat
  groups : Rat
  forest : Rat
  paths : Rat
  change : Rat

/-- None of these data assert a cost bound at the lower reward.
The two price integrals are the identities identifying the actual
growth periods with the allocation of the reference prices. -/
structure Data (I : Instance V) (T : Hierarchy V) (E G : Graph V) (M F S X : Region V)
    (v : V) (lam δ : Rat) (w : Window) (b : Prices V) (e : Arc V) : Prop where
  alloc : Allocation I T X b.rows lam b.rowError
  prior : ∀ z, M z ∨ Covered T M z ∨ (b.rows z = [] ∧ ¬ X z)
  periods : ∀ t ∈ b.periods, ValidPeriod T E G M F S v t
  active : integral Period.active b.periods = priceOn I b.rows F
  leaf : integral Period.chain b.periods = chainPrice I b.rows S v
  claimed : b.discount ≤ integral Period.discount b.periods
  edges : b.forest ≤ integral Period.incidence b.periods + b.edgeSlack
  early : integral Period.allowance b.periods + b.edgeSlack ≤
      b.groups + 6 * b.time + b.degreeError
  comparison : Path.Adjusted I b.rows X w.original b.common b.separating b.slack b.interior
    b.time b.change δ
  truncation : b.common ≤ b.time + 3 * b.tol
  time : 0 ≤ b.time
  tolerance : 2 * ((I.vertices.length : Rat) * b.rowError) +
      b.degreeError + 6 * b.tol ≤ w.tolerance
  gaps : e.cost ≤ 2 * b.forest + b.paths - 2 * w.gain + w.winGain + w.boundary + b.change
  routing : Transport.Routing I w.winGain w.saving w.alpha b.discount b.paths b.interior

theorem deletion_charge (p : Point T E G M F S v) {s : Slot V}
    {δ : Rat} {w : Window} {b : Prices V} {e : Arc V}
    (data : Data I T E G M F S X v lam δ w b e)
    (quota : s.target = rewardSet I X)
    (baseBound : 2 * (w.original - w.gain) - w.saving + w.alpha +
      2 * b.groups + w.boundary + 2 * w.tolerance ≤ s.base) :
    e.cost ≤ s.base + 4 * lam * (rewardSet I (rest F (one v)) - s.target) + δ := by
  have period := integrated p _ data.periods
  rw [data.active,data.leaf] at period
  have deg : b.forest ≤ 2 * priceOn I b.rows F - 2 * chainPrice I b.rows S v -
      b.discount + b.groups + 6 * b.time + b.degreeError := by
    have := data.claimed
    have := data.edges
    have := data.early
    grind
  have pay := payment p data.alloc data.prior
  rw [← quota] at pay
  have f := forest_at_lower_credit deg pay data.comparison.spec.1 data.truncation data.time data.tolerance
  exact charge_jump f data.gaps (data.routing.bound I) baseBound data.comparison.spec.2

end Orienteering.Prune
