import Orienteering.LandmarkAnchor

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

open Growth.Completion (unit credit)
open Batch (pin)
variable {s : Growth.State V} {F : List (Frame V)} {ρ : Rat} {out : Result V}

variable {B δ κ τ : Rat} {q : Trip V} {z₀ : V} {a c : List (Trip V)}

variable {w : Rat} {f : Proposal V} {rows : V → List (Prune.Atom V)}
open Prune.Path (steps)

open Growth.Completion.Restricted
variable {anc anc' : List V} {φ : Pairs V → Rat}

variable {G J : Pairs V} {P : Prune.Region V → Prop} {α : Rat}

open Growth.Completion
variable {r' : Settings V} {f' : Proposal V} {js : List Job} {limit : Rat}

variable {idx : Nat} {chosen : Rat → Proposal V}


def jobAt (I : Instance V) (A : V → Bool) (lam w : Rat) (u v : V) (ys : List V) :=
  setting I (base I A lam u w) u w (route u v ys)

def rowsAt (I : Instance V) (A : V → Bool) (lam w : Rat) (u v : V) (ys : List V)
    (n k : Nat) : List (Proposal V) :=
  (Landmark.menu I (base I A lam u w) u v w n k).filterMap fun pair =>
    if pair.1 = ys then some pair.2 else none

def movesAt (I : Instance V) (A : V → Bool) (lam t w B : Rat) (u v : V) (ys : List V)
    (n k : Nat) : Moves V :=
  (rowsAt I A lam w u v ys n k).flatMap fun f =>
    (rowsAt I A t w u v ys n k).flatMap fun f' =>
      transit I (jobAt I A lam w u v ys) t (500*w) B f f'

def shortAt (I : Instance V) (A : V → Bool) (lam w B : Rat) (u v : V) (ys : List V)
    (f : Proposal V) :=
  arcs (short I (jobAt I A lam w u v ys) B f)

theorem rows_mem :
    f ∈ rowsAt I A lam w u v ys n k ↔
      (ys,f) ∈ Landmark.menu I (base I A lam u w) u v w n k := by
  rw [rowsAt,List.mem_filterMap]
  constructor
  · rintro ⟨⟨zs,h⟩,m,hit⟩
    dsimp only at hit
    split at hit
    · next e =>
      subst zs
      cases hit
      exact m
    contradiction
  intro m
  exact ⟨(ys,f),m,if_pos rfl⟩

def Schedule (I : Instance V) [DecidableEq V] (A : V → Bool) (w B : Rat)
    (u v : V) (xs ys : List V) (n k : Nat) (chosen : Rat → Proposal V) :=
  ∀ lam, 0 ≤ lam →
    chosen lam ∈ rowsAt I A lam w u v ys n k ∧
    Rich I (jobAt I A lam w u v ys) (route u v ys) (steps u v xs) B (chosen lam)

/-- Choose one proposal at each price in the analysis. The same proposal
at a shared price must work in the two adjacent ranges. -/
theorem schedule (many : EveryPrice I x u v xs ys w idx n k) (fixed : A x) :
    ∃ chosen, Schedule I A w ((idx:Rat)*w) u v xs ys n k chosen := by
  have h (lam : Rat) : ∃ f, 0 ≤ lam →
      f ∈ rowsAt I A lam w u v ys n k ∧
      Rich I (jobAt I A lam w u v ys) (route u v ys) (steps u v xs) ((idx:Rat)*w) f := by
    by_cases p : 0 ≤ lam
    · obtain ⟨f,m,r⟩ := many A fixed lam p
      exact ⟨f,fun _ => ⟨rows_mem.mpr m,r⟩⟩
    exact ⟨⟨[],[]⟩,fun q => False.elim (p q)⟩
  exact ⟨fun lam => Classical.choose (h lam),fun lam => Classical.choose_spec (h lam)⟩

end Orienteering.Discount.Landmark
