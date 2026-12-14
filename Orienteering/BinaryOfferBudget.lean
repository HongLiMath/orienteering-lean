import Orienteering.BinaryReplayMaps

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

def evaluated {X : Type} (f : Eval X) : Result X := ⟨f.out,f.work⟩

theorem times_work {X : Type} {a : Result X} {u : Eval X}
    (e : u.out = a.out) (v : u.work ≤ w) (z : 0 < a.work) :
    (evaluated u).out = a.out ∧ (evaluated u).work ≤ (w+1)*a.work :=
  ⟨e,Nat.le_trans (Nat.le_trans v (Nat.le_succ w))
    (by simpa using Nat.mul_le_mul_left (w+1) z)⟩

theorem offer_bounds (l : (Evaluation.offerWalk I plan j xs es).work ≤ n)
    (r : plan.n ≤ n) :
    PlanSize plan n ∧ xs.length ≤ n ∧ es.length ≤ n ∧
    0 < (Evaluation.offerWalk I plan j xs es).work := by
  have z := unit_le I.vertices.length
    (32*(xs.length+plan.gaps.length+(Evaluation.patched I plan j es).out.length+
      (Evaluation.throughChord I plan.x plan.y plan.H es).out.length+8))
  simp only [Evaluation.offerWalk,Evaluation.patched] at z l ⊢
  exact ⟨⟨by omega,by omega,r⟩,by omega,by omega,by omega⟩

structure Ready (T : Tables V) (I : Instance V) (k n j w : Nat) : Prop where
  data : ∃ B, Data k T I B
  size : I.vertices.length ≤ n
  cost : offerWalkCost k n j ≤ w

theorem Ready.offer (r : Ready T I k n j w) (le : plan.n ≤ n)
    (xs : List V) (es : List (V × V)) :
    Sim n w (evaluated (offerWalk I T k n j plan xs es)) (Evaluation.offerWalk I plan j xs es) := by
  intro l
  obtain ⟨s,x,d,p⟩ := offer_bounds l le
  obtain ⟨_,a⟩ := r.data
  obtain ⟨e,t⟩ := offer_walk a r.size d s x j
  exact times_work e (Nat.le_trans t r.cost) p
end Mixing

end Orienteering.Binary
