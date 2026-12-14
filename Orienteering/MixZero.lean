import Orienteering.MixFirst

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

namespace Mix
open Restricted
variable {b a : Wood V} {l r η limit : Rat} {u : Rat} {js : List Job} {m k : Nat}
  {pre post ds : List (Frame V)} {d : Frame V} {c : V → V} {C B X : Region V}


theorem no_edges (a : Sound I A s) (strict : ∀ x y, s.rep x ≠ s.rep y → 0 < s.gap I x y)
    (n : Nat) : links (initialPart I s 0 n) = [] := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases e : next I s with
    | none => simp [initialPart,e,links]
    | some p =>
      obtain ⟨t,d⟩ := p
      have nn : 0 ≤ t := delay a e
      by_cases test : t ≤ 0
      · have h : t = 0 := by grind
        subst t
        cases d with
        | join i j =>
          obtain ⟨sep,eq,_⟩ := edge_time (chosen_link e)
          have := strict i j sep
          simp only [State.increase,ite_self,Rat.zero_add] at eq
          grind
        | deactivate v =>
          have cont := ih (a.step e) (by
            intro x y ne
            simpa [step,change,State.retire,State.advance,State.increase,State.gap,Rat.add_zero]
              using strict x y ne)
          simp [initialPart,e,Rat.le_refl,show (0 : Rat) - 0 = 0 by grind,links] at cont ⊢
          exact cont
      simp [initialPart,e,test,links]

theorem quiet (a : Sound I A s) (no : ∀ i j, next I s ≠ some (0,.join i j)) (n : Nat) :
    links (initialPart I s 0 n) = [] := by
  cases n with
  | zero => rfl
  | succ n =>
    cases e : next I s with
    | none => simp [initialPart,e,links]
    | some p =>
      obtain ⟨t,d⟩ := p
      have nn : 0 ≤ t := delay a e
      by_cases test : t ≤ 0
      · have h : t = 0 := by grind
        subst t
        cases d with
        | join i j => exact (no i j e).elim
        | deactivate v =>
          have strict : ∀ x y, s.rep x ≠ s.rep y → 0 < s.gap I x y := by
            intro x y ne
            simpa [State.increase,Rat.zero_add] using strict_at_expiry a e ne
          exact no_edges a strict _
      simp [initialPart,e,test,links]

theorem joins_zero (a : Sound I A s) (b : Sound I A q) (same : Equal s q) (n : Nat) :
    links (initialPart I s 0 n) = links (initialPart I q 0 n) := by
  induction n generalizing s q with
  | zero => rfl
  | succ n ih =>
    by_cases yes : ∃ x y, next I s = some (0,.join x y)
    · obtain ⟨x,y,e⟩ := yes
      have k := same.same b e
      have eq := ih (a.step e) (b.step k) (same.merge I x y)
      simp only [initialPart,e,k,if_pos Rat.le_refl,show (0 : Rat) - 0 = 0 by grind]
      exact congrArg (List.cons (x,y)) eq
    rw [quiet a (fun x y e => yes ⟨x,y,e⟩),quiet b (fun x y e => yes ⟨x,y,same.flip.same a e⟩)]

theorem zero (I : Instance V) (A : V → Bool) (lo : 0 ≤ l) (hi : 0 ≤ r) :
    links (frames I A l 0) = links (frames I A r 0) :=
  joins_zero (Growth.initial I A lo) (Growth.initial I A hi) ⟨rfl,rfl,rfl,rfl⟩ _


end Mix

end Orienteering.Growth.Completion
