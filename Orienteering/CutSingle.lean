import Orienteering.CutSpaced
import Orienteering.ParamPrices
import Orienteering.Pieces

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


omit [DecidableEq V] in
theorem side_zero (no : count D (steps x y xs) = 0) (z : V) (m : z ∈ route x y xs) :
    D z ↔ D x := by
  have bound := end_crossing D x y xs
  have same : D x ↔ D y := by
    unfold indicator at bound
    split at bound <;> grind
  apply Classical.byContradiction
  intro neg
  have := Prune.Path.detour D same (xs := xs) (z := z) m (fun k => neg k.symm)
  grind

omit [DecidableEq V] in
theorem split_once (once : count D (steps x y xs) = 1) :
    ∃ ls u v rs, route x y xs = (ls++[u])++v::rs ∧
      (∀ z ∈ ls++[u], D z ↔ D x) ∧ (∀ z ∈ v::rs, ¬(D z ↔ D x)) := by
  induction xs generalizing x with
  | nil =>
    refine ⟨[],x,y,[],rfl,?_,?_⟩
    · simp
    have ne : ¬(D x ↔ D y) := by
      simp only [count,steps,total,Rat.add_zero,indicator] at once
      split at once <;> grind
    intro z m
    obtain rfl := List.mem_singleton.mp m
    exact fun e => ne e.symm
  | cons u xs ih =>
    change indicator D (x,u) + count D (steps u y xs) = 1 at once
    by_cases e : D x ↔ D u
    · rw [indicator,if_pos e,Rat.zero_add] at once
      obtain ⟨ls,j,k,rs,eq,l,r⟩ := ih once
      refine ⟨x::ls,j,k,rs,?_,?_,?_⟩
      · change x :: route u y xs = _
        rw [eq]; rfl
      · intro z m
        rcases List.mem_cons.mp m with rfl | m
        · exact Iff.rfl
        exact (l z m).trans e.symm
      exact fun z m k => r z m (k.trans e)
    rw [indicator,if_neg e] at once
    have no : count D (steps u y xs) = 0 := by grind
    refine ⟨[],x,u,xs++[y],rfl,by simp,?_⟩
    intro z m k
    exact e (k.symm.trans (side_zero no _ m))

omit [DecidableEq V] in
theorem split_ends (ed : Strip.Ends x y vs) :
    (x = y ∧ vs = [x]) ∨ ∃ o, vs = route x y o := by
  obtain ⟨⟨as,rfl⟩,right⟩ := ed
  cases as with
  | nil => exact .inl ⟨(Strip.end_single right).symm,rfl⟩
  | cons v vs =>
    obtain ⟨o,e⟩ := Strip.end_cons right
    right; exact ⟨o,congrArg (List.cons x) e⟩

end

end Orienteering.Growth.Cuts
