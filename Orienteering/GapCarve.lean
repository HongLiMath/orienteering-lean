import Orienteering.GapParity

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

namespace Gap
open Growth.Completion Growth.Param Prune Euler
variable {a b u v : V} {e : V × V} {xs ys : List V} {D : Region V}


/-- Walk towards y, discarding each occurrence as we use it. At a
branch test whether the next vertex can still reach y after deletion. -/
def carve (I : Instance V) (x y : V) (es : Pairs V) : Nat → Pairs V
  | 0 => es
  | n+1 =>
    if x = y then es else
    match es.find? (takeable I es x y) with
    | none => es
    | some e => carve I (Euler.other x e) y (es.erase e) n

theorem carve_size (I : Instance V) (x y : V) (es : Pairs V) (n : Nat) :
    (carve I x y es n).Sublist es := by
  induction n generalizing x es with
  | zero => exact .refl _
  | succ n ih =>
    rw [carve]
    split
    · exact .refl _
    split
    · exact .refl _
    exact (ih _ _).trans List.erase_sublist

theorem carve_spec (fuel : es.length ≤ n) (h : Link I es x y) :
    let ds := carve I x y es n
    Toggle x y es ds ∧ total (metric I) ds + I.d x y ≤ total (metric I) es := by
  induction n generalizing es x with
  | zero =>
    have eq : es = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst es
    have same : x = y := h
    subst y
    exact ⟨unchanged _ _,by simp only [carve,I.diag]; grind⟩
  | succ n ih =>
    rw [carve]
    by_cases eq : x = y
    · subst y
      rw [if_pos rfl]
      exact ⟨unchanged _ _,by rw [I.diag]; grind⟩
    rw [if_neg eq]
    cases k : es.find? (takeable I es x y) with
    | none =>
      obtain ⟨e,m,yes⟩ := takeable_exists h eq
      exact False.elim (List.find?_eq_none.mp k e m yes)
    | some e =>
      have m := List.mem_of_find?_eq_some k
      have test : takeable I es x y e := List.find?_some k
      obtain ⟨hit,yes⟩ := (Bool.and_eq_true ..).mp test
      have side := endpoints hit
      have perm := List.perm_cons_erase m
      have size := perm.length_eq
      rw [List.length_cons] at size
      let z := Euler.other x e
      obtain ⟨p,le⟩ := ih (es := es.erase e) (x := z) (by omega) (of_decide_eq_true yes)
      refine ⟨(remove m side).trans p,?_⟩
      have edge : metric I e = I.d x z := by
        have either : e = (x,z) ∨ e = (z,x) := side
        rcases either with a | a
        · exact congrArg (metric I) a
        exact (congrArg (metric I) a).trans (I.symm _ _)
      have triangle := I.triangle x z y
      change total (metric I) (carve I z y (es.erase e) n) + _ ≤ _
      rw [perm_total perm _,total,edge]
      grind


end Gap

end Orienteering.Discount
