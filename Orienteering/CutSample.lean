import Orienteering.CutWindows
import Orienteering.ParamPrices

namespace Orienteering.Growth.Cuts
open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A p : V → Bool}
  {fs gs : List (Frame V)} {s q b c : State V} {lam t d u : Rat} {x y z w : V}
  {m n : Nat} {S : V → Prop}

open Param Classical
variable {g : Region V → Rat} {η : Rat}

open Prune.Path
noncomputable section
variable {Q : Region V} {D : Region V} {μ : V → V → Rat} {o : Offer V}

variable {v : V} {ρ : Rat}

open Trim

variable {ds levels : List (Atom V)} {aa bb : Atom V} {rows : V → List (Atom V)}

variable {F : Rat → Rat} {offset : Rat}

variable {l r limit : Rat} {js : List Job} {rs : List Rat} {flags : List (V → Bool)}

variable {xs : List V} {ins outs : Pairs V}

variable {ys vs ls rs₀ : List V} {f : V → Bool} {a : V} {R γ : Rat}

variable {i j : V} {lo hi : List V}

open Completion.Restricted Completion.Mix
variable {step : Frame V} {H : Pairs V}


theorem action_age (act : Action I s q) (z : V) : q.age z = s.age z := by
  cases act <;> rfl

theorem fixed_clock (run : Course I A n s t q) (fixed : A x = true) :
    q.age x = s.age x + t := by
  induction run with
  | finish sp =>
    rw [age_at,State.increase,if_pos (always_active sp.initial fixed)]
  | more sp _ act _ ih =>
    rw [ih,action_age act,age_at,State.increase,if_pos (always_active sp.initial fixed)]
    grind

theorem sample_clock (I : Instance V) (fixed : A x = true) (pn : 0 ≤ lam) (nn : 0 ≤ t) :
    (sample I A lam t).age x = t := by
  obtain ⟨_,_,k⟩ := sample_course I fixed pn nn
  rw [fixed_clock k fixed]
  exact Rat.zero_add _

theorem two_fixed (a : A x = true) (b : A y = true) (pn : 0 ≤ lam) (nn : 0 ≤ t)
    (dist : I.d x y ≤ 2*t) :
    (sample I A lam t).rep x = (sample I A lam t).rep y := by
  obtain ⟨_,_,k⟩ := sample_course I a pn nn
  apply Classical.byContradiction
  intro ne
  have := k.clean.edges x y ne
  rw [sample_clock I a pn nn,sample_clock I b pn nn] at this
  grind

theorem one_fixed (a : A x = true) (pn : 0 ≤ lam) (nn : 0 ≤ t) (dist : I.d x y ≤ t) :
    (sample I A lam t).rep x = (sample I A lam t).rep y := by
  obtain ⟨_,_,k⟩ := sample_course I a pn nn
  apply Classical.byContradiction
  intro ne
  have u := k.clean.edges x y ne
  rw [sample_clock I a pn nn] at u
  have := k.sound.elapsed y
  grind

/-- The comparison supplies a chain in the metric. This certificate
works for every multiplier and survives all changes to vertex rewards. -/
inductive Together (I : Instance V) (A : V → Bool) (t : Rat) : V → V → Prop where
  | refl (v) : Together I A t v v
  | ball {x y} (a : A x = true) (d : I.d x y ≤ t) : Together I A t x y
  | link {x y} (a : A x = true) (b : A y = true) (d : I.d x y ≤ 2*t) : Together I A t x y
  | symm {x y} : Together I A t x y → Together I A t y x
  | trans {x y z} : Together I A t x y → Together I A t y z → Together I A t x z

omit [DecidableEq V] in
theorem Together.transfer (h : Together I A t x y) {J : Instance V} (eq : J.d = I.d) :
    Together J A t x y := by
  induction h with
  | refl => exact .refl _
  | ball a d => exact .ball a (by rw [eq]; exact d)
  | link a b d => exact .link a b (by rw [eq]; exact d)
  | symm _ k => exact k.symm
  | trans _ _ k l => exact k.trans l

theorem Together.merged (h : Together I A t x y) (pn : 0 ≤ lam) (nn : 0 ≤ t) :
    (sample I A lam t).rep x = (sample I A lam t).rep y := by
  induction h with
  | refl => rfl
  | ball a d => exact one_fixed a pn nn d
  | link a b d => exact two_fixed a b pn nn d
  | symm _ k => exact k.symm
  | trans _ _ k l => exact k.trans l

end

end Orienteering.Growth.Cuts
