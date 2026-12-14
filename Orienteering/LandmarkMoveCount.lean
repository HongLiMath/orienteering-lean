import Orienteering.LandmarkRowCount
import Orienteering.LandmarkSequence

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


theorem moves_count (left : Param.visits units (rowsAt I A lam w u v ys n k) ≤ p)
    (right : Param.visits units (rowsAt I A t w u v ys n k) ≤ p) (B : Rat) :
    (movesAt I A lam t w B u v ys n k).length ≤ p*(p*(16*p+6)) := by
  obtain ⟨l,a⟩ := units_bound _ left
  obtain ⟨r,b⟩ := units_bound _ right
  unfold movesAt
  refine Nat.le_trans (flat_bound ?_) (Nat.mul_le_mul_right _ l)
  intro f mf
  refine Nat.le_trans (flat_bound ?_) (Nat.mul_le_mul_right _ r)
  intro f' mf'
  have := a f mf
  have := b f' mf'
  apply Nat.le_trans (transit_count ..)
  omega

omit [DecidableEq V] in
theorem one_visit {X : Type} (g : X → Nat) {vs : List X} {y : X} (mem : y ∈ vs) :
    g y ≤ Param.visits g vs := by
  induction vs with
  | nil => contradiction
  | cons z zs ih =>
    rw [Param.visits]
    rcases List.mem_cons.mp mem with e | m
    · rw [e]; exact Nat.le_add_right _ _
    exact Nat.le_trans (ih m) (Nat.le_add_left _ _)

theorem rows_count (fixed : A x) (pos : 0 ≤ lam) (wp : 0 ≤ w)
    (ps : List V) (listed : ps ∈ words I.vertices 418) (u v : V) (ys : List V) (n k : Nat) :
    Param.visits units (rowsAt (screen I x u w ps) A lam w u v ys n k) ≤
      allBound n k I.vertices.length := by
  apply Nat.le_trans (rows_work ..)
  apply Nat.le_trans _ (all_work fixed pos wp I u v n k)
  unfold allWork
  exact one_visit (fun ps => let J := screen I x u w ps; menuWork J (base J A lam u w) u v w n k) listed

theorem uniform_moves (n k : Nat) :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (A : V → Bool)
      (lam t w B : Rat) (x u v : V) (ps ys : List V), A x → 0 ≤ lam → 0 ≤ t → 0 ≤ w →
      ps ∈ words I.vertices 418 →
      (movesAt (screen I x u w ps) A lam t w B u v ys n k).length ≤ C*(I.vertices.length+1)^d := by
  have h := all_poly n k
  obtain ⟨C,d,z⟩ := h.times (h.times (((Poly.constant 16).times h).plus (Poly.constant 6)))
  refine ⟨C,d,?_⟩
  intro V _ I A lam t w B x u v ps ys fx lo hi wp m
  exact Nat.le_trans (moves_count (rows_count fx lo wp ps m u v ys n k)
    (rows_count fx hi wp ps m u v ys n k) B) (z _)

end Orienteering.Discount.Landmark
