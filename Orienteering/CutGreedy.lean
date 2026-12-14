import Orienteering.CutUniform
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

open Completion.Restricted Completion.Mix
variable {step : Frame V} {H : Pairs V}


/-- Keep the first vertex at distance more than t from the last one
kept. The omitted initial vertex is the argument x. -/
def nextSamples (I : Instance V) (t : Rat) (x : V) : List V → List V
  | [] => []
  | y :: ys => if I.d x y ≤ t then nextSamples I t x ys else y :: nextSamples I t y ys

def Fine (I : Instance V) (t : Rat) (x : V) : List V → Prop
  | [] => True
  | y :: ys => I.d x y ≤ t ∧ Fine I t y ys

def FarApart (I : Instance V) (t : Rat) (x : V) : List V → Prop
  | [] => True
  | y :: ys => t < I.d x y ∧ FarApart I t y ys

omit [DecidableEq V] in
theorem greedy_order (I : Instance V) (t : Rat) (x : V) (xs : List V) :
    (nextSamples I t x xs).Sublist xs ∧ FarApart I t x (nextSamples I t x xs) := by
  induction xs generalizing x with
  | nil => exact ⟨.slnil,trivial⟩
  | cons y ys ih =>
    rw [nextSamples]
    split
    · exact ⟨(ih x).1.cons _,(ih x).2⟩
    next bad => exact ⟨(ih y).1.cons₂ _,Rat.not_le.mp bad,(ih y).2⟩

omit [DecidableEq V] in
theorem greedy_join (near : I.d z x ≤ t) (short : Fine I t x xs) (root : A z = true)
    (keep : ∀ v ∈ nextSamples I t z xs, A v = true) :
    ∀ v ∈ x::xs, Together I A t z v := by
  induction xs generalizing x z with
  | nil =>
    intro v m
    obtain rfl := List.mem_singleton.mp m
    exact .ball root near
  | cons y ys ih =>
    intro v m
    rcases List.mem_cons.mp m with rfl | m
    · exact .ball root near
    rw [nextSamples] at keep
    split at keep
    · next d => exact ih d short.2 root keep v m
    have step := I.triangle z x y
    have := short.1
    have pin := keep y (.head _)
    have both : Together I A t z y := .link root pin (by grind)
    have diag : I.d y y ≤ t := by rw [I.diag]; exact Rat.le_trans (I.nonneg x y) short.1
    exact both.trans (ih diag short.2 pin (fun u h => keep u (.tail _ h)) v m)

omit [DecidableEq V] in
theorem far_take (sep : FarApart I t x xs) (n : Nat) : FarApart I t x (xs.take n) := by
  induction xs generalizing n x with
  | nil => simp [FarApart]
  | cons y ys ih =>
    cases n with
    | zero => trivial
    | succ n => exact ⟨sep.1,ih sep.2 n⟩

omit [DecidableEq V] in
theorem variation_lower (sep : FarApart I t x xs) :
    (xs.length:Rat)*t ≤ Strip.along I.d (x::xs) := by
  induction xs generalizing x with
  | nil => simp [Strip.along,Rat.zero_mul,Rat.le_refl]
  | cons y ys ih =>
    have := ih sep.2
    have := sep.1
    rw [List.length_cons,Rat.natCast_add,Strip.along]
    grind

end

end Orienteering.Growth.Cuts
