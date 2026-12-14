import Orienteering.GrowthSum

namespace Orienteering.Growth
open Prune DP
variable {V : Type} [DecidableEq V] {I : Instance V} {s : State V} {A : V → Bool}
  {t lam : Rat} {x y : V} {o : Offer V}

variable {fs : List (Frame V)} {D B : Region V}


/-- The remaining budgets are used only in the proof. The program only stores
their sum at each finite block. -/
structure Account (I : Instance V) (A : V → Bool) (s : State V) (f : V → Rat) : Prop where
  nonneg : ∀ z, A z = false → 0 ≤ f z
  sum : ∀ r ∈ s.roots, s.fixed r = false → groupSum I s r f = s.cash r

structure Debit (I : Instance V) (A : V → Bool) (s : State V) (t : Rat)
    (f d : V → Rat) : Prop where
  nonneg : ∀ z, 0 ≤ d z
  cap : ∀ z, A z = false → d z ≤ f z
  sum : ∀ r ∈ s.roots, groupSum I s r d = s.increase t r

variable {f d : V → Rat}

omit [DecidableEq V] in
theorem unmarked (a : Sound I A s) {r z : V} (fin : s.fixed r = false)
    (eq : s.rep z = r) : A z = false := by
  have hi := a.marked z
  rw [eq,fin] at hi
  cases e : A z with
  | false => rfl
  | true =>
    have := hi.mpr ⟨z,e,eq⟩
    contradiction

theorem Account.one_block (a : Sound I A s) (ok : next I s = some o)
    (b : Account I A s f) (r : V) (m : r ∈ s.roots) :
    ∃ pay : V → Rat, (∀ z, s.rep z = r → 0 ≤ pay z ∧ (A z = false → pay z ≤ f z)) ∧
      groupSum I s r pay = s.increase o.1 r := by
  have root := a.root _ m
  have low : 0 ≤ s.increase o.1 r := by
    have := delay a ok
    unfold State.increase
    split
    · assumption
    exact Rat.le_refl
  cases fixed : s.fixed r with
  | true =>
    have h := a.marked r
    rw [root] at h
    obtain ⟨z,az,rz⟩ := h.mp fixed
    refine ⟨fun u => if u = z then s.increase o.1 r else 0,?_,?_⟩
    · intro u _
      dsimp only
      by_cases eq : u = z
      · subst u
        simp [az,low]
      rw [if_neg eq]
      exact ⟨Rat.le_refl,b.nonneg u⟩
    · have eq := single_sum I.once z (fun _ => s.increase o.1 r)
      rw [if_pos (I.complete _)] at eq
      unfold groupSum
      exact Eq.trans (congr_total _ (by intro u _; dsimp only; grind)) eq
  | false =>
    let cap := fun z => if s.rep z = r then f z else 0
    have pos : ∀ z, 0 ≤ cap z := by
      intro z
      unfold cap
      split
      · next e => exact b.nonneg z (unmarked a fixed e)
      exact Rat.le_refl
    have high : s.increase o.1 r ≤ total cap I.vertices := by
      change _ ≤ groupSum I s r f
      rw [b.sum _ m fixed,State.increase]
      split
      · next active =>
        have le := affordable ok active (by rw [root,fixed])
        rwa [root] at le
      · simpa only [root] using a.balance r
    obtain ⟨pay,p,eq⟩ := distribute I.once cap pos low high
    refine ⟨pay,?_,?_⟩
    · intro z e
      exact ⟨(p z).1,fun _ => by simpa [cap,e] using (p z).2⟩
    · refine Eq.trans (congr_total _ ?_) eq
      intro z _
      have bnd := p z
      unfold cap at bnd
      split <;> grind

/-- Choose payments independently in disjoint blocks. -/
theorem Account.debit (a : Sound I A s) (ok : next I s = some o)
    (b : Account I A s f) : ∃ d, Debit I A s o.1 f d := by
  let pay := fun r (m : r ∈ s.roots) => Classical.choose (b.one_block a ok r m)
  let d := fun z => pay (s.rep z) (a.listed z) z
  refine ⟨d,fun z => ((Classical.choose_spec (b.one_block a ok _ (a.listed z))).1 z rfl).1,
    fun z => ((Classical.choose_spec (b.one_block a ok _ (a.listed z))).1 z rfl).2,?_⟩
  intro r m
  refine (group_congr (I := I) (s := s) r (f := d) (g := pay r m) ?_).trans
    (Classical.choose_spec (b.one_block a ok r m)).2
  intro z e
  subst r
  rfl

theorem Account.advance (a : Sound I A s) (b : Account I A s f)
    (p : Debit I A s t f d) :
    Account I A (s.advance I t) (fun z => f z - d z) := by
  constructor
  · intro z az
    have := p.cap z az
    grind
  · intro r m finite
    have id := a.root _ m
    change groupSum I s _ _ = _
    rw [group_sub,b.sum r m finite,p.sum _ m]
    change s.fixed r = false at finite
    simp [State.advance,State.increase,State.active,id,finite]
    split <;> grind

theorem Account.merge (a : Sound I A s) (b : Account I A s f) (x y : V) :
    Account I A (s.merge I x y) f := by
  refine ⟨b.nonneg,?_⟩
  intro r m fin
  simp [State.merge] at m fin
  rw [group_merge _ _ _ _ m.2]
  simp only [State.merge,column_eq]
  split
  · next eq =>
    rw [if_pos eq] at fin
    rw [b.sum _ (a.listed x) fin.1,b.sum _ (a.listed y) fin.2]
  · next ne =>
    rw [if_neg ne] at fin
    exact b.sum _ m.1 fin

theorem Account.step (a : Sound I A s) (ok : next I s = some o)
    (b : Account I A s f) (p : Debit I A s o.1 f d) :
    Account I A (step I s o) (fun z => f z - d z) := by
  have h := b.advance a p
  obtain ⟨t,e⟩ := o
  cases e with
  | deactivate => exact ⟨h.nonneg,h.sum⟩
  | join x y => exact h.merge (a.advance ok) x y

theorem Account.empty (a : Sound I A s) (b : Account I A s f)
    (fin : s.fixed (s.rep x) = false) (zero : s.cash (s.rep x) = 0) (z : V)
    (e : s.rep z = s.rep x) : f z = 0 := by
  have m := b.sum _ (a.listed x) fin
  let g := fun v => if s.rep v = s.rep x then f v else 0
  have pos : ∀ v, 0 ≤ g v := by
    intro v
    unfold g
    split
    · next e => exact b.nonneg v (unmarked a fin e)
    exact Rat.le_refl
  have upper := one_le I.vertices (f := g) (fun u _ => pos u) (I.complete z)
  change g z ≤ groupSum I s _ _ at upper
  have low := pos z
  rw [m,zero] at upper
  simp only [g,if_pos e] at low upper
  grind

end Orienteering.Growth
