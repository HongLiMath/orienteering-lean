import Orienteering.EulerRun

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

namespace Euler
variable {a b u v : V} {e : V × V} {xs ys : List V}


/-- Even for guesses with incorrect parities, the recursion tree has
one internal node per consumed occurrence. -/
theorem work_bound (x : V) (es : List (V × V)) (n : Nat) :
    let p := follow x es n
    p.calls + 2*p.rest.length = 2*es.length+1 ∧
    p.visits.length + 2*p.rest.length = 2*es.length := by
  induction n generalizing x es with
  | zero => simp only [follow,List.length_nil]; omega
  | succ n ih =>
    rw [follow]
    cases k : es.find? (incident x) with
    | none => simp only [List.length_nil]; omega
    | some e =>
      have size := (List.perm_cons_erase (List.mem_of_find?_eq_some k)).length_eq
      rw [List.length_cons] at size
      have p := ih (other x e) (es.erase e)
      have c := ih x (follow (other x e) (es.erase e) n).rest
      simp only [join,List.length_append,List.length_cons] at *
      omega

def walk (x y : V) (es : List (V × V)) :=
  tidy x y (follow x es es.length).visits

theorem walk_size (x y : V) (es : List (V × V)) :
    (walk x y es).length ≤ 2*es.length ∧ (follow x es es.length).calls ≤ 2*es.length+1 := by
  have bound := work_bound x es es.length
  have cut := (tidy_sublist x y (follow x es es.length).visits).length_le
  unfold walk
  dsimp only at bound
  omega

variable {p : Result V}

theorem covered (d : Done I x y es p) (m : e ∈ es) :
    e.1 ∈ x :: p.visits ↔ e.2 ∈ x :: p.visits := by
  rcases d.split e m with left | hit
  · constructor
    · intro v
      exact False.elim (d.closed _ v _ left (decide_eq_true (.inl rfl)))
    intro v
    exact False.elim (d.closed _ v _ left (decide_eq_true (.inr rfl)))
  exact iff_of_true hit.1 hit.2

theorem walk_spec (I : Instance V) (par : Parity x y es) {G : Prune.Graph V}
    (whole : Prune.Connected G (members xs) Prune.full) (root : x ∈ xs)
    (edges : ∀ u ∈ xs, ∀ v ∈ xs, G.edge u v → (u,v) ∈ es ∨ (v,u) ∈ es) :
    xs ⊆ route x y (walk x y es) ∧ length I x y (walk x y es) ≤ total (metric I) es := by
  let p := follow x es es.length
  have done : Done I x y es p := follow_spec I par (Nat.le_refl _)
  have all (v : V) (m : v ∈ xs) : v ∈ x :: p.visits := by
    apply Classical.byContradiction
    intro missed
    obtain ⟨a,b,⟨ma,mb,hit,no,link⟩,_⟩ :=
      whole (members (x :: p.visits)) x v root trivial m trivial (.head _) missed
    rcases edges a ma b mb link with e | e
    · exact no ((covered done e).mp hit)
    exact no ((covered done e).mpr hit)
  constructor
  · intro v m
    have hit := all v m
    unfold walk
    change v ∈ route x y (tidy x y p.visits)
    simp only [route,List.mem_cons,List.mem_append,mem_tidy] at hit ⊢
    grind
  have cut := shortcut_length I x y (tidy_sublist x y p.visits)
  have cost := done.length_eq
  have pos := total_nonneg p.rest (f := metric I) (fun e _ => I.nonneg _ _)
  change length I x y (tidy x y p.visits) ≤ _
  grind


end Euler

end Orienteering.Discount
