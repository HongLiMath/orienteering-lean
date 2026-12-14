import Orienteering.ParamVector
import Orienteering.HybridScan

namespace Orienteering.Growth.Param.Timed

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x y : V} {g : Region V → Rat} {t u z η lam : Rat} {m n k : Nat}
  {fs gs : List (Frame V)} {i j : V} {l r limit : Rat} {js : List Job}

/-- Price up to a specified time, including just the elapsed part of
the last growth period. All zero-time moves at that time are taken. -/
def front (I : Instance V) (g : Region V → Rat) (s : State V) (t : Rat) : Nat → Rat
  | 0 => period s t g
  | n+1 =>
    match next I s with
    | none => period s t g
    | some o =>
      if o.1 ≤ t then period s o.1 g + front I g (step I s o) (t-o.1) n
      else period s t g

def amount (I : Instance V) (A : V → Bool) (lam t : Rat) (g : Region V → Rat) :=
  front I g (start I A lam) t (3*I.vertices.length)

theorem drive (g : Region V → Rat) (a : Sound I A s) (fixed : A x = true) (pos : 0 ≤ t)
    (fuel : s.rank ≤ n) : ∃ k ≤ n, Drive I A g k s t (front I g s t n) := by
  induction n generalizing s t with
  | zero =>
    have stop : next I s = none := by
      cases e : next I s with
      | none => rfl
      | some p => have := rank_drop a e; omega
    obtain ⟨sp,cl⟩ := terminal_span a stop fixed pos
    rw [front]
    exact ⟨0,Nat.le_refl _,.finish sp cl⟩
  | succ n ih =>
    rw [front]
    split
    · next e =>
      obtain ⟨sp,cl⟩ := terminal_span a e fixed pos
      exact ⟨0,Nat.zero_le _,.finish sp cl⟩
    · next p e =>
      have sp := whole_span a e
      split
      · next le =>
        have lt := rank_drop a e
        obtain ⟨k,small,tail⟩ := ih (t := t-p.1) (a.step e) (by grind) (by omega)
        exact ⟨k+1,by omega,.more sp le (action_of_next e) tail⟩
      · next gt =>
        exact ⟨0,Nat.zero_le _,.finish (sp.front pos (by grind)) (sp.clear pos (by grind))⟩


theorem continuous (I : Instance V) (fixed : A x = true) (w : Weights g)
    (pos : 0 ≤ u) (le : u ≤ z) (clock : 0 ≤ t) :
    Dist (amount I A u t g) (amount I A z t g) ((z-u)*scale I) := by
  have enough (a : Rat) : (start I A a).rank ≤ 3*I.vertices.length := by
    simp only [State.rank,start]; omega
  obtain ⟨n,small,sm⟩ := drive g (initial I A pos) fixed clock (enough _)
  obtain ⟨m,big,lg⟩ := drive g (initial I A (Rat.le_trans pos le)) fixed clock (enough _)
  have h := synchronized w (6*I.vertices.length) sm lg (initial_close I A le)
    (locked_start I A z) (by omega)
  rw [show (z-u)*scale I = modulus I (6*I.vertices.length) * ((z-u)*peak I.w I.vertices)
    by unfold scale; grind]
  exact h

end Orienteering.Growth.Param.Timed
