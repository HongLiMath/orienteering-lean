import Orienteering.RingCount

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}

namespace Window
open Batch Reserve
variable {jobs : List (Group V)} {walks : Group V → List (V × V)} {sol : Group V → List (Trip V)}
  {links zs : List (V × V)} {a l r u : V} {t g k rad D : Rat} {p B : Nat}
  {Z points : List V} {base : V → Bool} {rings : List (Ring V)}


/-- The window presents both constructions. Geometric information about
the comparison walk only enters the proof of which one to use. -/
structure Choice (V : Type) where
  trips : List (Trip V)
  claims : List (Block V)

def Choice.steps (h : Choice V) := arcs h.trips
def Choice.refund (h : Choice V) := 2 * total Block.weight h.claims
def Choice.saving (I : Instance V) (h : Choice V) := 2*h.refund - total (metric I) h.steps

def directTrip (e : V × V) : Trip V := ⟨e.1,e.2,[e]⟩
def closedTrip (z : Ring V) : Trip V := ⟨z.root,z.root,z.arcs⟩
def baseline (jobs : List (Group V)) (links : List (V × V)) := jobs.flatMap Group.qs ++ links

def viaFlow (I : Instance V) (fs : List (Frame V)) (jobs : List (Group V))
    (links : List (V × V)) (sol : Group V → List (Trip V)) : Choice V :=
  ⟨unionPaths jobs sol ++ links.map directTrip,claimed I fs jobs sol⟩

def viaRings (fs : List (Frame V)) (jobs : List (Group V)) (links : List (V × V))
    (rings : List (Ring V)) : Choice V :=
  ⟨(baseline jobs links).map directTrip ++ rings.map closedTrip,earned fs (allSides rings)⟩

def options (I : Instance V) (A base : V → Bool) (lam D g : Rat) (n p B : Nat)
    (jobs : List (Group V)) (links : List (V × V)) :=
  let fs := (run I A lam).periods
  viaFlow I fs jobs links (solveGroup I A lam D n p) ::
    (menu I A lam g base B).map (viaRings fs jobs links)

structure Correct (A : V → Bool) (fs : List (Frame V)) (Z : List V)
    (jobs : List (Group V)) (links : List (V × V)) (h : Choice V) : Prop where
  trails : ∀ q ∈ h.trips, A q.src ∧ A q.dst ∧ Trail q.src q.dst q.arcs
  balance : ∀ v, total (divergence v) h.steps = total (divergence v) (baseline jobs links)
  once : h.claims.Sublist (increments fs)
  seen : ∀ b ∈ h.claims, touches b h.steps ∧ ∀ v ∈ Z, ¬b.mask v

structure Terminals (A : V → Bool) (jobs : List (Group V)) (links : List (V × V))
    (Z : List V) : Prop where
  marked : ∀ e ∈ baseline jobs links, A e.1 ∧ A e.2
  skip : ∀ j ∈ jobs, ∀ x ∈ Z, ¬ j.zone.vet x

omit [DecidableEq V] in
theorem singletons (es : List (V × V)) : arcs (es.map directTrip) = es := by
  induction es with
  | nil => rfl
  | cons e es ih => exact congrArg (e :: ·) ih

theorem flow_steps (I : Instance V) (fs : List (Frame V)) (jobs : List (Group V))
    (links : List (V × V)) (sol : Group V → List (Trip V)) :
    (viaFlow I fs jobs links sol).steps = allArcs jobs sol ++ links := by
  simp only [viaFlow,Choice.steps,arcs,List.flatMap_append,allArcs]
  exact congrArg (_ ++ ·) (singletons links)

theorem ring_steps (fs : List (Frame V)) (jobs : List (Group V)) (links : List (V × V))
    (rings : List (Ring V)) :
    (viaRings fs jobs links rings).steps = baseline jobs links ++ walk rings := by
  simp only [viaRings,Choice.steps,arcs,List.flatMap_append]
  have h := singletons (baseline jobs links)
  unfold arcs at h
  rw [h,List.flatMap_map]
  rfl

theorem options_size (I : Instance V) (A base : V → Bool) (pos : 0 ≤ lam) (D g : Rat)
    (n p B : Nat) (jobs : List (Group V)) (links : List (V × V)) :
    (options I A base lam D g n p B jobs links).length ≤ (choices I.vertices.length)^B + 1 := by
  simp only [options,List.length_cons,List.length_map]
  exact Nat.succ_le_succ (menu_size I A pos g base B)


end Window

end Orienteering.Discount
