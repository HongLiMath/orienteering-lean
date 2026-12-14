import Orienteering.BinaryRunMenus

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
open Evaluation (Motion)
open Discount (Trip)
open Growth.Completion.Restricted.Series.Loops (Scheme)
variable {y : Rat} {cfg : Scheme V} {U : Motion V}
    {ls hs bs : List (List (Trip V))}

def menuRoom (N h t j m K D : Nat) :=
  Evaluation.useRate N h t j m K D + 3*N + h + t

theorem ready_of_both
    (u : Data k T I B) (pr : Forest.MatchesBoth I A k l (f,g) θ)
    (lo : 0 ≤ θ.1) (hi : 0 ≤ θ.2) (v : Holds b q η)
    (num : 3*I.vertices.length ≤ n) (j m : Nat) :
    let c := Forest.capacity k 0 l (3*k)
    PairReady T I k n j (factor k n c m b j) c m b f g
      (Meter.evaluate I A θ.1).out (Meter.evaluate I A θ.2).out q η := by
  have s : I.vertices.length ≤ n := by omega
  refine ⟨⟨⟨B,u⟩,s,?_⟩,?_,?_,pr.1,pr.2,?_,?_,v⟩
  · exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)
  · exact Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_right ..)
  · exact Nat.le_add_left ..
  · rw [Meter.evaluate_eq]
    exact Nat.le_trans (Growth.length_bound I A lo) num
  · rw [Meter.evaluate_eq]
    exact Nat.le_trans (Growth.length_bound I A hi) num

theorem menu_bounds (pl : PlanSize plan h) (mo : Evaluation.SmallMotion U t)
    (lo : 0 ≤ x) (hi : 0 ≤ y) (I : Instance V) (A : V → Bool) (cfg : Scheme V)
    (η : Rat) (m j : Nat) :
    let n := menuRoom I.vertices.length h t j m cfg.small cfg.large
    3*I.vertices.length ≤ n ∧ plan.n ≤ n ∧ U.last.length ≤ n ∧
      (Evaluation.useMotion I A plan cfg x y η j m U).work ≤ n := by
  have f := (Evaluation.use_motion_le I A cfg lo hi pl mo η j m).work
  have l := pl.rounds
  have r := mo.last
  simp only [menuRoom]
  omega

end Mixing

end Orienteering.Binary
