import Orienteering.LandmarkSchedule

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


omit [DecidableEq V] in
theorem flat_visits {X Y : Type} (f : X → List Y) (g : Y → Nat) (xs : List X) :
    Param.visits g (xs.flatMap f) = Param.visits (fun x => Param.visits g (f x)) xs := by
  have append (a b : List Y) :
      Param.visits g (a ++ b) = Param.visits g a + Param.visits g b := by
    induction a with
    | nil => simp [Param.visits]
    | cons v a ih => rw [List.cons_append,Param.visits,Param.visits,ih,Nat.add_assoc]
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,append,ih,Param.visits]

theorem rows_work (I : Instance V) (A : V → Bool) (lam w : Rat) (u v : V) (ys : List V)
    (n k : Nat) :
    Param.visits units (rowsAt I A lam w u v ys n k) ≤
      menuWork I (base I A lam u w) u v w n k := by
  let r := base I A lam u w
  have project (ls : List (List V × Proposal V)) :
      Param.visits units (ls.filterMap fun t => if t.1 = ys then some t.2 else none) ≤
        Param.visits (fun p => units p.2) ls := by
    induction ls with
    | nil => exact Nat.le_refl _
    | cons z zs ih =>
      by_cases h : z.1 = ys
      · simp only [List.filterMap_cons,h,if_true,Param.visits]
        exact Nat.add_le_add_left ih _
      simp only [List.filterMap_cons,if_neg h,Param.visits]
      exact Nat.le_trans ih (Nat.le_add_left _ _)
  refine Nat.le_trans (project (Landmark.menu I r u v w n k)) ?_
  rw [Landmark.menu,flat_visits,menuWork]
  unfold r
  generalize solve I _ u v k = entries
  induction entries with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    rw [Param.visits,Param.visits]
    exact Nat.add_le_add (Nat.le_add_left _ _) ih

omit [DecidableEq V] in
theorem units_bound (ls : List (Proposal V)) (h : Param.visits units ls ≤ n) :
    ls.length ≤ n ∧ ∀ f ∈ ls, units f ≤ n := by
  induction ls generalizing n with
  | nil => simp
  | cons f ls ih =>
    rw [Param.visits] at h
    have pos : 1 ≤ units f := by unfold units; omega
    obtain ⟨l,e⟩ := ih (Nat.le_refl _)
    rw [List.length_cons,List.forall_mem_cons]
    exact ⟨by omega,by omega,fun z m => Nat.le_trans (e _ m) (by omega)⟩

end Orienteering.Discount.Landmark
