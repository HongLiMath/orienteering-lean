import Orienteering.LandmarkBuild

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

variable {r : Settings V} (ok : Valid I r x)

open Growth.Completion (onPath)
variable {pins : List V} {us vs : List (Trip V)}

variable {xs ys zs : List V}


/-- Each entry records one invocation of the single-request solver.
Keep a marker for a rejected request so that no trial has to be
repeated when the two ways to close the walks are tested. -/
abbrev Entry (V : Type) := (V × V) × Option (Trip V)

def ledger (I : Instance V) (r : Settings V) (cheap : Bool) (H : Pairs V) :
    Pairs V → List (Entry V)
  | [] => []
  | e::qs =>
    let path := trial I r H e
    if keep I r cheap H e path then
      (e,some ⟨e.1,e.2,path⟩) :: ledger I r cheap (H++path) qs
    else (e,none) :: ledger I r cheap H qs

def hits (log : List (Entry V)) := log.filterMap Prod.snd
def misses (log : List (Entry V)) :=
  log.filterMap fun z => if z.2.isSome then none else some z.1

def insertTrips : List (Entry V) → List (Trip V) → List (Trip V)
  | [], _ => []
  | (_,some a)::log, us => a::insertTrips log us
  | (_,none)::log, a::us => a::insertTrips log us
  | (_,none)::_, [] => []

theorem count_ledger (I : Instance V) (r : Settings V) (cheap : Bool) (H qs : Pairs V) :
    (ledger I r cheap H qs).length = qs.length := by
  induction qs generalizing H with
  | nil => rfl
  | cons e qs ih =>
    rw [ledger]
    split <;> rw [List.length_cons,List.length_cons,ih]

theorem recover_hits (I : Instance V) (r : Settings V) (cheap : Bool) (H qs : Pairs V) :
    hits (ledger I r cheap H qs) = scan I r cheap H qs := by
  induction qs generalizing H with
  | nil => rfl
  | cons e qs ih =>
    rw [ledger,scan]
    split
    · exact congrArg (List.cons _) (ih _)
    exact ih _

theorem recover_misses (I : Instance V) (r : Settings V) (H qs : Pairs V) :
    misses (ledger I r true H qs) = omitted I r H qs := by
  induction qs generalizing H with
  | nil => rfl
  | cons e qs ih =>
    rw [ledger,omitted]
    split
    · exact ih _
    exact congrArg (List.cons _) (ih _)

theorem recover_blend (I : Instance V) (r : Settings V) (H qs : Pairs V) (us : List (Trip V)) :
    insertTrips (ledger I r true H qs) us = blend I r H qs us := by
  induction qs generalizing H us with
  | nil => rfl
  | cons e qs ih =>
    rw [ledger,blend.eq_def]
    dsimp only
    split
    · exact congrArg (List.cons _) (ih _ _)
    cases us with
    | nil => rfl
    | cons a us => exact congrArg (List.cons _) (ih _ _)

end Orienteering.Discount.Landmark
