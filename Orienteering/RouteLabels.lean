import Orienteering.GrowthSum

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

/-- Directed paths are lists of arc occurrences. Their endpoints are
part of the specification, including the empty path at a vertex. -/
inductive Trail : V → V → List (V × V) → Prop where
  | nil (x) : Trail x x []
  | cons {v x y es} : Trail v y es → Trail x y ((x,v)::es)

def weighs (cost : V × V → Rat) (es : List (V × V)) := total cost es

def better (cost : V × V → Rat) (es ds : List (V × V)) :=
  if weighs cost es ≤ weighs cost ds then es else ds

def choose (cost : V × V → Rat) (start : List (V × V)) : List (List (V × V)) → List (V × V)
  | [] => start
  | p :: ps => better cost p (choose cost start ps)

section
omit [DecidableEq V]

theorem choice {ps : List (List (V × V))} :
    (choose cost es ps = es ∨ choose cost es ps ∈ ps) ∧
    weighs cost (choose cost es ps) ≤ weighs cost es ∧
    ∀ p ∈ ps, weighs cost (choose cost es ps) ≤ weighs cost p := by
  induction ps with
  | nil => exact ⟨Or.inl rfl,Rat.le_refl,by simp⟩
  | cons p ps ih =>
    rw [choose,better]
    obtain ⟨mem,low,ok⟩ := ih
    split
    · next h =>
      refine ⟨Or.inr (.head _),Rat.le_trans h low,?_⟩
      intro q m
      rcases List.mem_cons.mp m with rfl | t
      · exact Rat.le_refl
      exact Rat.le_trans h (ok _ t)
    · next h =>
      refine ⟨mem.imp_right (fun t => List.Mem.tail _ t),low,?_⟩
      intro q m
      rcases List.mem_cons.mp m with rfl | t
      · grind
      exact ok _ t

end

/-- Bellman recurrence with one materialized column per iteration.
No simplicity assumption on a shortest walk is needed. -/
def direct (x y : V) := if x = y then [] else [(x,y)]

def options (I : Instance V) (prev : V → List (V × V)) (x : V) :=
  I.vertices.map fun v => (x,v) :: prev v

def solveTo (I : Instance V) (cost : V × V → Rat) (y : V) : Nat → V → List (V × V)
  | 0 => fun x => direct x y
  | n+1 =>
    let prev := solveTo I cost y n
    column I (fun _ => []) fun x => choose cost (prev x) (options I prev x)

theorem solve_spec (I : Instance V) (cost : V × V → Rat) (y : V) (n : Nat) (x : V) :
    Trail x y (solveTo I cost y n x) ∧ (solveTo I cost y n x).length ≤ n+1 := by
  induction n generalizing x with
  | zero =>
    simp only [solveTo,direct]
    split
    · next eq => subst x; exact ⟨.nil _,by simp⟩
    exact ⟨.cons (.nil _),by simp⟩
  | succ n ih =>
    rw [solveTo,column_eq]
    rcases (choice (cost := cost) (es := solveTo I cost y n x)
      (ps := options I (solveTo I cost y n) x)).1 with eq | mem
    · rw [eq]; exact ⟨(ih x).1,Nat.le_succ_of_le (ih x).2⟩
    obtain ⟨v,_,eq⟩ := List.mem_map.mp mem
    rw [← eq]
    exact ⟨.cons (ih v).1,Nat.succ_le_succ (ih v).2⟩

theorem solve_min (I : Instance V) (cost : V × V → Rat) (p : Trail x y es)
    (le : es.length ≤ n) : weighs cost (solveTo I cost y n x) ≤ weighs cost es := by
  induction n generalizing x es with
  | zero =>
    have e : es = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst es
    cases p
    simp [solveTo,direct,Rat.le_refl]
  | succ n ih =>
    rw [solveTo,column_eq]
    have c := (choice (cost := cost) (es := solveTo I cost y n x)
      (ps := options I (solveTo I cost y n) x)).2
    cases p with
    | nil => exact Rat.le_trans c.1 (ih (.nil _) (Nat.zero_le _))
    | @cons v x y es t =>
      have mem : (x,v) :: solveTo I cost y n v ∈ options I (solveTo I cost y n) x :=
        List.mem_map.mpr ⟨_,I.complete v,rfl⟩
      have k := ih t (Nat.le_of_succ_le_succ le)
      refine Rat.le_trans (c.2 _ mem) ?_
      unfold weighs at *
      rw [total,total]
      grind

end Orienteering.Discount
