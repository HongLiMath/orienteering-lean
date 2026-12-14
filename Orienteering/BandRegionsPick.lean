import Orienteering.BandRegionsMenu

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

variable {b : Plan V} {W β : Rat} {L R : Discount.Gap.Slot V → Rat}
  {anchors ys zs : List V} {slot : DP.Slot V} {μ err : Rat}

namespace Restricted
variable {B X C Y : Region V} {J : Region V → Prop} {d : Frame V} {ε : Rat} {u : V}

namespace Series
open Virtual Return
variable {l r limit η τ δ : Rat} {H' H₀ H₁ ds qs : Pairs V} {us ws : V → List (Atom V)} {m n k : Nat} {js : List Job} {rs ls : List V} {hs : List (Pairs V)}

open Discount
variable {ms ns : Moves V} {a h w' : V} {e : V × V} {D₀ D₁ κ : Rat}
  {z₀ : Zone V} {ts ps₀ : List (Trip V)} {j₀ : Group V} {old new : Pairs V}

variable {e₀ : Trip V} {α : Rat} {P : Pairs V → Prop}

variable {bs₀ cs : List (Discount.Block V)} {c₀ : Discount.Block V} {jobs : List (Group V)}
  {sol alt : Group V → List (Trip V)} {walks : Group V → Pairs V} {p₀ : Nat}

variable {amount : Group V → Rat} {other : List (Group V)} {rng : Group V → V}

variable {gs₀ : List (Gap.Slot V)} {x₀ y₀ : V} {devs links : Pairs V} {R₀ ρ : Rat}

variable {d₀ : Layout V} {g₀ : Gap.Slot V}

namespace Loops
open Classical
variable {K U₀ : Pairs V} {φ : Pairs V → Rat} {limit₀ excess₀ : Rat} {z₁ : Trip V} {rings : List (Trip V)}

variable {oldLoops newLoops : List (Trip V)} {leftZone rightZone : Region V}
    {oldCost newCost : Rat}
variable (c : Data I A b l r η limit t κ α m n p₀ js anchors d₀ β L R walks)

open Discount.Reserve
variable {cfg : Scheme V} {ceiling : Rat} {points : List V} {radius rad : Rat}
  {p' : V → Bool} {res : Rat}

variable {cash goal leftCash rightCash leftGoal rightGoal : Rat}

namespace Regions
theorem pick {X Y : Type} (P : X → Y → Prop) (labels : List Y) (xs : List X)
    (all : ∀ x ∈ xs, ∃ z ∈ labels, P x z)
    (size : labels.length*n < xs.length) :
    ∃ z ∈ labels, ∃ ys : List X, ys.Sublist xs ∧ ys.length = n ∧ ∀ x ∈ ys, P x z := by
  induction labels generalizing xs with
  | nil =>
    cases xs with
    | nil => simp at size
    | cons x xs => obtain ⟨z,m,_⟩ := all x List.mem_cons_self; contradiction
  | cons z labels ih =>
    let test := fun x => decide (P x z)
    by_cases h : n ≤ (xs.filter test).length
    · refine ⟨z,List.mem_cons_self,_,(List.take_sublist n (xs.filter test)).trans List.filter_sublist,?_,?_⟩
      · rw [List.length_take,Nat.min_eq_left h]
      intro x mem
      exact of_decide_eq_true (List.mem_filter.mp ((List.take_sublist _ _).subset mem)).2
    let other := fun x => !(test x)
    have eq : (xs.filter test).length + (xs.filter other).length = xs.length := by
      clear all size h
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        cases hx : test x <;> simp [List.filter,other,hx] at ih ⊢ <;> omega
    have k : labels.length*n < (xs.filter other).length := by
      rw [List.length_cons,Nat.succ_mul] at size
      omega
    have sub (x) (m : x ∈ xs.filter other) : ∃ z ∈ labels, P x z := by
      obtain ⟨mx,no⟩ := List.mem_filter.mp m
      obtain ⟨a,ma,yes⟩ := all x mx
      rcases List.mem_cons.mp ma with rfl | mt
      · simp [other,test,yes] at no
      exact ⟨_,mt,yes⟩
    obtain ⟨a,ma,ys,hs,sz,ok⟩ := ih _ sub k
    exact ⟨a,List.mem_cons_of_mem _ ma,ys,hs.trans List.filter_sublist,sz,ok⟩

end Regions
end Loops
end Series
end Restricted
end Orienteering.Growth.Completion
