import Orienteering.BinaryExchangeScore

namespace Orienteering.Binary

namespace Mixing
open Bits Growth Flow
open Forest (Period Journal AtPeriod DescribesRun)
open Growth.Param (Wood)
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k m n b c j l i w h t N : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B L x η : Rat} {p q : Fraction}
    {f g : Journal V} {a d : Growth.Record V} {fs : List (Period V)} {gs : List (Frame V)}
    {u : Period V} {v : Frame V} {plan : Completion.Plan V}
    {es : List (V × V)} {flags : List V} {A : V → Bool}
    {π : Fraction × Fraction} {θ : Rat × Rat}
variable {tree nextTree : Wood V} {rules levels : List (V → Bool)}
    {xs ys : List V} {x₀ y₀ : V}
variable {edge t₀ : V × V} {allowed : V × V → Bool}
open Growth.Meter (Result)
open Evaluation (PlanSize)
variable {state : Growth.State V} {extra : Nat} {ms : Moves V}
open DP Growth.Param Growth.Param.Wood.Measure
open Growth.Completion.Virtual Discount.Recovery
open Prune (Pairs)

theorem test_rows {X : Type} {a b : Result (List X)} {z : Eval Bool}
    {P : Prop} [Decidable P] (v : 0 < i)
    (gate : i ≤ n → (z.out = true ↔ P) ∧ z.work ≤ w)
    (loop : Sim n w a b) (h : Nat) :
    Sim n w (if z.out then Evaluation.charged (z.work+h) a else ⟨[],z.work⟩)
      (if P then Evaluation.charged (i+h) b else ⟨[],i⟩) := by
  intro l
  have u : i ≤ n := by
    split at l <;> simp only [Evaluation.charged] at l <;> omega
  obtain ⟨e,t⟩ := gate u
  have f := small_le t v
  simp only [e]
  split at l
  · next hp =>
    simp only [if_pos hp]
    exact loop.pre (by rw [Nat.mul_add];exact Nat.add_le_add f (unit_le ..)) l
  · next hp =>
    simp only [if_neg hp]
    exact ⟨trivial,f⟩

def mixedStep (T : Tables V) (k n : Nat) (I : Instance V) (b : Completion.Plan V)
    (f g : Wood V) (r : Growth.Record V) (flags : List (V → Bool)) (j : Nat)
    (xs : List V) (x y : V) :=
  let z := improves I T k n j f g flags xs
  if z.out then
    let a := Evaluation.rebuildLevels I f r j
    Evaluation.charged (z.work+a.work) (exchanged T k n I b f a.out flags j xs x y)
  else ⟨[],z.work⟩

theorem Ready.step (r : Ready T I k n j w) (le : plan.n ≤ n)
    (cost : comparisonCost k n ≤ w) (f g : Wood V) (a : Growth.Record V)
    (rules : List (V → Bool)) (xs : List V) (x y : V) :
    Sim n w (mixedStep T k n I plan f g a rules j xs x y)
      (Evaluation.mixedStep I plan f g a rules j xs x y) := by
  unfold mixedStep Evaluation.mixedStep
  apply test_rows
  · omega
  case loop => exact r.exchanged_sim le f _ rules xs x y
  intro l
  obtain ⟨_,u⟩ := r.data
  obtain ⟨e,t⟩ := local_improves u l
  exact ⟨e,Nat.le_trans t cost⟩

end Mixing

end Orienteering.Binary
