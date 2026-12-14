import Orienteering.BinaryStageChanges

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

def releaseOne (T : Tables V) (k n : Nat) (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V)) (s : State V)
    (j : Nat) (xs : List V) (flags : List (V → Bool)) (p : V → Bool) :=
  let a := Evaluation.frameRules b.H fs j flags
  let c := omitRule j I a.out (some p)
  let u := Evaluation.pruneAt I b fs s j xs c.out
  let v := Evaluation.pruneAt I b fs s j u.out.1 a.out
  let rows := offerStages T k n I b fs j u.out.1 v.out.2
  Evaluation.charged (a.work+c.work+u.work+v.work) (Evaluation.firstRows I.vertices.length rows)

def releaseAll (T : Tables V) (k n : Nat) (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V)) (s : State V)
    (j : Nat) (xs : List V) : List (V → Bool) → Result (List (DP.Arc V))
  | [] => ⟨[],1⟩
  | p::ps =>
    Evaluation.joinRows (releaseOne T k n I b fs s j xs (p::ps) p) (releaseAll T k n I b fs s j xs ps)

def expandRows (T : Tables V) (k n : Nat) (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V))
    (s : State V) (j : Nat) (xs : List V) :=
  let c := blockList I fs s
  Evaluation.charged (setupWork fs.length I.vertices.length)
    (Evaluation.collect (fun p => releaseAll T k n I b fs s j xs [p]) c)

def expandBlocksAt (T : Tables V) (k n : Nat) (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V))
    (s : State V) (j : Nat) :=
  Evaluation.allBlocks I fs s j (expandRows T k n I b fs s j)

def returned (T : Tables V) (k n : Nat) (I : Instance V) (b : Completion.Plan V) (f g : Growth.Record V)
    (j : Nat) (flags : List (V → Bool)) :=
  Evaluation.allBlocks I f.periods f.last j (fun xs => releaseAll T k n I b g.periods g.last j xs flags)

def changeRows (T : Tables V) (k n : Nat) (I : Instance V) (b : Completion.Plan V) (f : Growth.Record V)
    (j : Nat) (ms : Moves V) :=
  Evaluation.collect (fun p : Pairs V × Pairs V =>
    offersFor T k n I (reroute b p.1) f.periods f.last j p.2) ms

theorem Ready.release (r : Ready T I k n j w) (le : plan.n ≤ n) (gs : List (Frame V))
    (s : Growth.State V) (xs : List V) (rules : List (V → Bool)) (p : V → Bool) :
    Sim n w (releaseOne T k n I plan gs s j xs rules p)
      (Evaluation.releaseOne I plan gs s j xs rules p) := by
  unfold releaseOne Evaluation.releaseOne
  apply Sim.charge
  apply Sim.first
  exact r.stages le gs _ _

theorem Ready.release_all (r : Ready T I k n j w) (le : plan.n ≤ n) (gs : List (Frame V))
    (s : Growth.State V) (xs : List V) (rules : List (V → Bool)) :
    Sim n w (releaseAll T k n I plan gs s j xs rules)
      (Evaluation.releaseAll I plan gs s j xs rules) := by
  induction rules with
  | nil => exact Sim.same n w ⟨[],1⟩
  | cons p ps ih =>
    rw [releaseAll,Evaluation.releaseAll]
    exact (r.release le gs s xs (p::ps) p).join ih

theorem Ready.expand (r : Ready T I k n j w) (le : plan.n ≤ n) (gs : List (Frame V))
    (s : Growth.State V) :
    Sim n w (expandBlocksAt T k n I plan gs s j) (Evaluation.expandBlocksAt I plan gs s j) := by
  apply sim_blocks
  intro xs
  unfold expandRows Evaluation.expandRows
  apply Sim.charge
  apply sim_collect
  exact fun p => r.release_all le gs s xs [p]

theorem Ready.returned_sim (r : Ready T I k n j w) (le : plan.n ≤ n)
    (a d : Growth.Record V) (rules : List (V → Bool)) :
    Sim n w (returned T k n I plan a d j rules) (Evaluation.returned I plan a d j rules) :=
  sim_blocks I a.periods a.last j (fun xs => r.release_all le d.periods d.last xs rules)

theorem Ready.change_rows (r : Ready T I k n j w) (le : plan.n ≤ n)
    (a : Growth.Record V) (ms : Moves V) :
    Sim n w (changeRows T k n I plan a j ms) (Evaluation.changeRows I plan a j ms) := by
  unfold changeRows Evaluation.changeRows
  apply sim_collect
  intro p
  exact r.offers_for (plan:=reroute plan p.1) le a.periods a.last p.2

end Mixing

end Orienteering.Binary
