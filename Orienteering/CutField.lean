import Orienteering.CutForcing
import Orienteering.ParamPrices

namespace Orienteering.Growth.Cuts
open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A p : V → Bool}
  {fs gs : List (Frame V)} {s q b c : State V} {lam t d u : Rat} {x y z w : V}
  {m n : Nat} {S : V → Prop}

open Param Classical
variable {g : Region V → Rat} {η : Rat}

open Prune.Path
section
variable {Q : Region V} {D : Region V} {μ : V → V → Rat} {o : Offer V}

variable {v : V} {ρ : Rat}

open Trim

variable {ds levels : List (Atom V)} {aa bb : Atom V} {rows : V → List (Atom V)}

variable {F : Rat → Rat} {offset : Rat}

variable {l r limit : Rat} {js : List Job} {rs : List Rat} {flags : List (V → Bool)}

variable {xs : List V} {ins outs : Pairs V}

variable {ys vs ls rs₀ : List V} {f : V → Bool} {a : V} {R γ : Rat}

variable {i j : V} {lo hi : List V}


/-- The core is known before either bounding cut. -/
def middle (I : Instance V) (a x y : V) (γ : Rat) (v : V) :=
  decide (v = x ∨ v = y ∨ (I.d a x + 6*γ < I.d a v ∧ I.d a v < I.d a y - 6*γ))

def available (I : Instance V) (a x y : V) (γ : Rat) (lo hi : List V) (v : V) :=
  middle I a x y γ v ||
    decide (v ∉ lo ∧ v ∈ hi ∧ (I.d x v ≤ 50*γ ∨ I.d y v ≤ 50*γ))

def eraseAtEnds (I : Instance V) (a x y : V) (γ : Rat) (lo hi : List V) (v : V) :=
  middle I a x y γ v || !available I a x y γ lo hi v

theorem erase_eq (I J : Instance V) (a x y : V) (γ : Rat) (lo hi : List V) :
    muted (muted J (available I a x y γ lo hi)) (eraseAtEnds I a x y γ lo hi) =
      muted J (middle I a x y γ) := by
  have e : (fun v => if eraseAtEnds I a x y γ lo hi v then
      (if available I a x y γ lo hi v then J.w v else 0) else 0) =
      fun v => if middle I a x y γ v then J.w v else 0 := by
    funext v
    unfold eraseAtEnds available
    cases middle I a x y γ v <;> simp <;> grind
  unfold muted
  congr 1

theorem erase_close (I : Instance V) (a x y : V) (γ : Rat) (lo hi : List V) :
    closeToEnds I (eraseAtEnds I a x y γ lo hi) x y (50*γ) := by
  intro z m
  simp only [eraseAtEnds,available,Bool.or_eq_false_iff,Bool.not_eq_false',Bool.or_eq_true,
    decide_eq_true_eq] at m
  grind

theorem available_in (bound : InOrder I a γ lo hi x y)
    (left : x ∉ lo ∧ x ∈ hi) (right : y ∉ lo ∧ y ∈ hi)
    (yes : available I a x y γ lo hi v = true) :
    v ∉ lo ∧ v ∈ hi := by
  simp only [available,middle,Bool.or_eq_true,decide_eq_true_eq] at yes
  rcases yes with (rfl|rfl|⟨k,l⟩) | h
  · exact left
  · exact right
  · exact ⟨fun m => Rat.not_lt.mpr (bound.1 v m) k,bound.2 v l⟩
  exact ⟨h.1,h.2.1⟩

theorem available_on (nn : 0 ≤ γ) (lim : Strip.Limited I a γ vs)
    (ed : Strip.Ends x y vs) (v : V) (m : v ∈ vs) (pay : v ∉ lo ∧ v ∈ hi) :
    available I a x y γ lo hi v = true := by
  have := start_span nn lim ed.1 m
  have := end_span nn lim ed.2 m
  simp only [available,middle,Bool.or_eq_true,decide_eq_true_eq]
  grind

end

end Orienteering.Growth.Cuts
