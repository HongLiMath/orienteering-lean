import Orienteering.LandmarkJointGain
import Orienteering.SeriesBuild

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


structure Funded (I : Instance V) [DecidableEq V] (A : V → Bool) (fs : List (Frame V))
    (pins : List V) (Z : Zone V) (τ : Rat) (H : Pairs V) : Prop where
  extra : Loops.Extra I A pins (accepts Z.allowed) H
  saving : ∃ P, Joint.Claim I A H P ∧ τ ≤ 4*prices fs (Joint.amount P) - total (metric I) H

theorem enlarge (g : Loops.Extra I A anc (accepts Z.allowed) H) (sub : anc ⊆ pins) :
    Loops.Extra I A pins (accepts Z.allowed) H := by
  refine ⟨g.net,?_,g.inside⟩
  intro K h x m
  obtain ⟨v,mv,e⟩ := g.paths _ h x m
  exact ⟨v,sub mv,e⟩

theorem claim_pair (ord : anc ⊆ anc' ∨ anc' ⊆ anc) (l : Rooted I A anc H) (r : Rooted I A anc' K)
    (a : H ⊆ G) (c : K ⊆ G) (all : Completion.Anchored I A G pins) :
    Joint.Claim I A G (Joint.either H anc K anc') := by
  rcases ord with h | h
  · exact Joint.mixed h l r a c all
  have eq : Joint.either H anc K anc' = Joint.either K anc' H anc := by
    funext D
    exact propext or_comm
  rw [eq]
  exact Joint.mixed h r l c a all

theorem moving (hist : History I A lam fs s) (ord : anc ⊆ anc' ∨ anc' ⊆ anc)
    (l : anc ⊆ pins) (r : anc' ⊆ pins)
    (base : Loops.Extra I A anc (accepts Z.allowed) H)
    (done : Loops.Extra I A anc' (accepts Z.allowed) K)
    (next : Loops.Short I A anc' (accepts Z.allowed) κ G)
    (room : τ + κ ≤ Loops.saving I fs anc H + profit I (unpaid fs anc H anc') K) :
    Funded I A fs pins Z τ ((H ++ K) ++ G) := by
  have extra := ((enlarge base l).join (enlarge done r)).join (enlarge next.1 r)
  refine ⟨extra,Joint.either H anc K anc',claim_pair ord base.paths done.paths
    (fun _ m => List.mem_append.mpr (.inl (List.mem_append.mpr (.inl m))))
    (fun _ m => List.mem_append.mpr (.inl (List.mem_append.mpr (.inr m))))
    extra.paths.anchored,?_⟩
  rw [account hist] at room
  rw [total_append]
  have := next.2
  grind

omit [DecidableEq V] in
theorem as_loop (h : Rings Z anc ts) (fx : ∀ z ∈ anc, A z)
    (m : q ∈ ts) (size : total (metric I) q.arcs ≤ κ) :
    Loops.Loop I A anc (accepts Z.allowed) κ q := by
  obtain ⟨r,z,e,path,legal⟩ := h q m
  exact ⟨fx _ r,r,z,e,path,fun _ w => Bool.and_eq_true_iff.mp (legal _ w),size⟩

end Orienteering.Discount.Landmark
