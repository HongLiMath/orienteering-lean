import Orienteering.GrowthDomination

namespace Orienteering.Growth
open Prune DP
variable {V : Type} [DecidableEq V] {I : Instance V} {s : State V} {A : V → Bool}
  {t lam : Rat} {x y : V} {o : Offer V}

variable {q b c : State V} {B : V → Bool} {u v μ : Rat}


variable {n m : Nat}

theorem Span.ready (p : Span I A s t) (endClear : Clear I (s.advance I t))
    (lo : 0 ≤ u) (le : u ≤ t) : Clear I (s.advance I u) := by
  by_cases eq : u = t
  · rw [eq]; exact endClear
  exact p.clear lo (by grind)

/-- Compare on the union of the two event schedules. At a tie the larger
process goes first. Hence at a merger in the smaller process the larger
one has no tight edge left between different blocks. -/
theorem compare_courses (ab : ∀ z, A z = true → B z = true)
    (small : Course I A n s t b) (large : Course I B m q t c)
    (init : Dominates I s q) : Dominates I b c := by
  suffices aux : ∀ k : Nat, ∀ {n m : Nat} {s q b c : State V} {t : Rat},
      Course I A n s t b → Course I B m q t c → Dominates I s q →
      n+m ≤ k → Dominates I b c from aux (n+m) small large init (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro n m s q b c t sm lg h fuel
    cases sm with
    | more => omega
    | finish p =>
      cases lg with
      | more => omega
      | finish r => exact h.during p r ab
  | succ k ih =>
    intro n m s q b c t sm lg h fuel
    cases sm with
    | finish p clean =>
      cases lg with
      | finish r => exact h.during p r ab
      | more r le move tail =>
        have atTime := h.during (p.front r.nonneg le) r ab
        have after := atTime.large_action r.last move
        exact ih (remaining_finish p clean r.nonneg le) tail after (by omega)
    | more p ple smallMove smallTail =>
      cases lg with
      | finish r clean =>
        have atTime := h.during p (r.front p.nonneg ple) ab
        have after := atTime.small_action p.last (r.ready clean p.nonneg ple) smallMove
        exact ih smallTail (remaining_finish r clean p.nonneg ple) after (by omega)
      | more r rle largeMove largeTail =>
        rename_i i d first j e second
        by_cases prior : e ≤ d
        · have atTime := h.during (p.front r.nonneg prior) r ab
          have after := atTime.large_action r.last largeMove
          exact ih (remaining_more p ple smallMove smallTail r.nonneg prior)
            largeTail after (by omega)
        · have le : d ≤ e := by grind
          have atTime := h.during p (r.front p.nonneg le) ab
          have after := atTime.small_action p.last (r.clear p.nonneg (by grind)) smallMove
          exact ih smallTail (remaining_more r rle largeMove largeTail p.nonneg le)
            after (by omega)

/-- Monotonicity of the two tests used in the multiplier search.
Both the multiplier and the permanent set may increase. -/
theorem monotone (I : Instance V) (ab : ∀ z, A z = true → B z = true)
    (fixed : A x = true) (pos : 0 ≤ μ) (order : μ ≤ lam) (clock : 0 ≤ t) :
    let a := sample I A μ t
    let b := sample I B lam t
    Dominates I a b ∧ ∀ z, a.active z → b.active z := by
  obtain ⟨n,_,p⟩ := sample_course I fixed pos clock
  obtain ⟨m,_,r⟩ := sample_course I (ab _ fixed) (Rat.le_trans pos order) clock
  have dom := compare_courses ab p r (start_order I A B order)
  exact ⟨dom,dom.activity p.sound r.sound ab p.clean⟩

theorem pair_test (I : Instance V) (fixed : A x = true) (pos : 0 ≤ μ) (order : μ ≤ lam)
    (clock : 0 ≤ t) (a b : V) (eq : (sample I A μ t).rep a = (sample I A μ t).rep b) :
    (sample I A lam t).rep a = (sample I A lam t).rep b :=
  (monotone I (B := A) (fun _ h => h) fixed pos order clock).1.refines eq

theorem live_test (I : Instance V) (fixed : A x = true) (pos : 0 ≤ μ) (order : μ ≤ lam)
    (clock : 0 ≤ t) (v : V) (live : (sample I A μ t).active v) :
    (sample I A lam t).active v :=
  (monotone I (B := A) (fun _ h => h) fixed pos order clock).2 _ live

end Orienteering.Growth
