import Orienteering.MixPath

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


/- A join at zero wins over all later offers, including zero
expirations. The order of offers breaks ties. -/
omit [DecidableEq V] in
theorem same_first {as bs cs : List (Offer V)} {o : Offer V} (zero : o.1 = 0)
    (left : first (as ++ bs) = some o) (absent : o ∉ bs)
    (pos : ∀ p ∈ as ++ cs, 0 ≤ p.1) : first (as ++ cs) = some o := by
  induction as with
  | nil =>
    rw [List.nil_append] at left
    exact (absent (first_min left).1).elim
  | cons a as ih =>
    rw [List.cons_append,first] at left ⊢
    by_cases eq : a = o
    · subst a
      cases e : first (as ++ cs) with
      | none => rfl
      | some b =>
        have le := pos b (.tail _ (first_min e).1)
        simp only [zero,if_pos le]
    cases e : first (as ++ bs) with
    | none => rw [e] at left; simp [eq] at left
    | some b =>
      rw [e] at left
      by_cases le : a.1 ≤ b.1
      · simp [le,eq] at left
      simp only [if_neg le,Option.some.injEq] at left
      subst b
      rw [ih e (fun p m => pos p (.tail _ m))]
      simp [le]

theorem offers_pos (a : Sound I A s) : ∀ p ∈ offers I s, 0 ≤ p.1 := by
  intro p m
  rcases offered.mp m with ⟨u,v,h⟩ | ⟨u,h⟩
  · unfold link at h
    have rel := a.feasible u v
    have half := Growth.half (s.gap I u v)
    unfold State.gap at *
    split at h <;> (try split at h) <;> (try split at h) <;> grind
  have := a.balance u
  unfold expiry at h
  split at h <;> grind

structure Equal (s q : State V) : Prop where
  roots : s.roots = q.roots
  live : s.live = q.live
  rep : s.rep = q.rep
  age : s.age = q.age

omit [DecidableEq V] in
theorem Equal.flip (r : Equal s q) : Equal q s :=
  ⟨r.roots.symm,r.live.symm,r.rep.symm,r.age.symm⟩

theorem Equal.merge (r : Equal s q) (I : Instance V) (x y : V) :
    Equal (step I s (0,.join x y)) (step I q (0,.join x y)) := by
  constructor <;>
    simp [step,change,State.merge,State.advance,State.increase,r.live,r.roots,r.rep,r.age]

theorem Equal.same (r : Equal s q) (b : Sound I A q) (e : next I s = some (0,.join i j)) :
    next I q = some (0,.join i j) := by
  have more := (chosen e).1
  have linkEq : link I s = link I q := by
    funext x y
    simp [link,State.gap,State.active,r.rep,r.age,r.live]
  rw [next,if_neg (Nat.not_le.mpr more)] at e
  rw [next,← r.roots,if_neg (Nat.not_le.mpr more)]
  rw [offers,linkEq] at e
  refine same_first rfl e ?_ (offers_pos b)
  intro m
  obtain ⟨v,_,h⟩ := List.mem_filterMap.mp m
  unfold expiry at h
  split at h <;> grind


end Mix

end Orienteering.Growth.Completion
