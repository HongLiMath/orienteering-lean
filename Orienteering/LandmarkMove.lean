import Orienteering.LandmarkFunded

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

def Step (I : Instance V) [DecidableEq V] (A : V → Bool) (fs : List (Frame V)) (pins : List V)
    (Z : Zone V) (τ : Rat) (H K : Pairs V) :=
  ∃ κ : Rat, 0 ≤ κ ∧ Both I A κ (Funded I A fs pins Z (τ+κ)) H K

theorem put_safe (hist : History I A lam fs s) (ord : anc ⊆ anc' ∨ anc' ⊆ anc)
    (l : anc ⊆ pins) (r : anc' ⊆ pins)
    (base : Loops.Extra I A anc (accepts Z.allowed) H)
    (done : Loops.Extra I A anc' (accepts Z.allowed) K)
    (nn : 0 ≤ κ) (all : ∀ q ∈ ts, Loops.Loop I A anc' (accepts Z.allowed) κ q)
    (safe : Loops.Safe (profit I (unpaid fs anc H anc')) (τ+κ+κ-Loops.saving I fs anc H) K ts) :
    Through (Step I A fs pins Z τ) (Loops.put (H ++ K) ts)
      (H ++ K) ((H ++ K) ++ arcs ts) := by
  induction safe with
  | stop =>
    simp only [arcs,List.flatMap_nil,List.append_nil]
    exact .stay _
  | @add K z ts yes _ ih =>
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp all
    have tail := ih (done.join (u.piece.extra u.fixed u.mem)) v
    have eq : (H ++ K) ++ arcs (z::ts) = ((H ++ K) ++ z.arcs) ++ arcs ts := by
      simp [arcs]
    rw [← List.append_assoc H K] at tail
    rw [eq,Loops.put]
    have pay (G : Pairs V) (ok : Loops.Short I A anc' (accepts Z.allowed) κ G) :
        Funded I A fs pins Z (τ+κ) ((H ++ K) ++ G) :=
      moving hist ord l r base done ok (by grind)
    have front : Through (Step I A fs pins Z τ)
        (lifted ((H ++ K) ++ ·) (Loops.attach z)) ((H ++ K) ++ []) ((H ++ K) ++ z.arcs) :=
      (Loops.attach_spec u nn).lifted _
        (fun _ _ p => ⟨κ,nn,p.1.left _,pay _ p.2.1,pay _ p.2.2⟩)
    rw [List.append_nil] at front
    exact front.append tail

end Orienteering.Discount.Landmark
