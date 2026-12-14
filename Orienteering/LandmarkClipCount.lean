import Orienteering.LandmarkReserve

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


omit [DecidableEq V] in
theorem slice_count (I : Instance V) (B : Rat) (x : V) (es : Pairs V) :
    let p := slice I B x es
    p.2.1.length + p.2.2.length = es.length := by
  induction es generalizing B x with
  | nil => rfl
  | cons e es ih =>
    rw [slice]
    split
    · simp; omega
    have h := ih (B-metric I e) e.2
    simp only [List.length_cons]
    omega

omit [DecidableEq V] in
theorem chop_count (I : Instance V) (B : Rat) (ts : List (Trip V)) :
    let p := chop I B ts
    p.1.length + p.2.length ≤ ts.length + 1 ∧
    (arcs p.1).length + (arcs p.2).length ≤ (arcs ts).length + 2 := by
  induction ts generalizing B with
  | nil => simp [chop,arcs]
  | cons q ts ih =>
    rw [chop]
    split
    · have h := slice_count I B q.src q.arcs
      simp only [snip,arcs,List.flatMap_cons,List.flatMap_nil,List.length_nil,List.length_append,
        List.length_cons]
      omega
    obtain ⟨a,c⟩ := ih (B-total (metric I) q.arcs)
    simp only [arcs,List.flatMap_cons,List.length_append,List.length_cons] at *
    omega

omit [DecidableEq V] in
theorem pieces_count (I : Instance V) (κ : Rat) (n : Nat) (ts : List (Trip V)) :
    let us := pieces I κ n ts
    us.length ≤ ts.length+n ∧ (arcs us).length ≤ (arcs ts).length+2*n := by
  induction n generalizing ts with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ n ih =>
    rw [pieces]
    split
    · obtain ⟨a,b⟩ := chop_count I κ ts
      obtain ⟨c,d⟩ := ih (chop I κ ts).2
      simp only [joined_arcs,List.length_append]
      omega
    dsimp only
    omega

omit [DecidableEq V] in
theorem first_count (I : Instance V) (bs : List (Block V)) (B : Rat) (n : Nat)
    (ts : List (Trip V)) :
    let us := firstGood I bs B n ts
    us.length ≤ ts.length+n ∧ (arcs us).length ≤ (arcs ts).length+2*n := by
  induction n generalizing ts with
  | zero =>
    change 0 ≤ _ ∧ 0 ≤ _
    omega
  | succ n ih =>
    rw [firstGood]
    have h := chop_count I B ts
    have i := ih (chop I B ts).2
    split <;> dsimp only <;> split <;> simp only [arcs,List.flatMap_nil,List.length_nil] at * <;> omega

end Orienteering.Discount.Landmark
