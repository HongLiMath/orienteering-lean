import Orienteering.LandmarkLong

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

omit [DecidableEq V]

variable {us vs : List (Trip V)} {pins : List V}

open Growth.Completion (onPath)

open Prune.Path (steps steps_split)
variable {r : Settings V} {xs ys zs : List V}

open Grid (pairs)
open Loops (retract focused retract_first)
variable {a : V} {w R low : Rat} {points : List V}


theorem pair_order (xmem : x ∈ xs) (ymem : y ∈ xs) :
    x = y ∨ (x,y) ∈ pairs xs ∨ (y,x) ∈ pairs xs := by
  induction xs with
  | nil => simp at xmem
  | cons z zs ih =>
    rcases List.mem_cons.mp xmem with rfl | m
    · rcases List.mem_cons.mp ymem with rfl | n
      · exact .inl rfl
      exact .inr (.inl (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,n,rfl⟩))))
    rcases List.mem_cons.mp ymem with rfl | n
    · exact .inr (.inr (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,m,rfl⟩))))
    rcases ih m n with e | p | p
    · exact .inl e
    · exact .inr (.inl (List.mem_append.mpr (.inr p)))
    exact .inr (.inr (List.mem_append.mpr (.inr p)))

theorem bin_width (lim : Strip.Limited I a R xs) (nn : 0 ≤ R) (room : R ≤ w)
    (mx : x ∈ xs) (my : y ∈ xs)
    (xy : 2*I.d a x ≤ 2*I.d a y + w) (yx : 2*I.d a y ≤ 2*I.d a x + w) :
    I.d x y ≤ w := by
  rcases pair_order mx my with e | h | h
  · rw [e,I.diag]; exact Rat.le_trans nn room
  · have := (Grid.projection I nn (lim _ h)).2
    grind
  rw [I.symm]
  have := (Grid.projection I nn (lim _ h)).2
  grind

/-- A bin stores a representative of the comparison strip, if
present. The program guesses these vertices from the entire input. -/
theorem bins (lim : Strip.Limited I a R xs) (nn : 0 ≤ R) (room : R ≤ w)
    (u : V) (low : Rat) (n : Nat) :
    ∃ points : List V, points.length ≤ n+1 ∧ points ⊆ xs ∧
      ∀ y ∈ xs, I.d u y ≤ 104*w → low ≤ 2*I.d a y → 2*I.d a y ≤ low+(n:Rat)*w →
        ∃ z ∈ points, I.d z y ≤ w := by
  induction n generalizing low with
  | zero =>
    by_cases e : ∃ z ∈ xs, 2*I.d a z = low
    · obtain ⟨z,m,h⟩ := e
      refine ⟨[z],Nat.le_refl _,by simpa using m,?_⟩
      intro y my _ l r
      exact ⟨z,.head _,bin_width lim nn room m my (by grind) (by grind)⟩
    refine ⟨[],Nat.zero_le _,by simp,?_⟩
    intro y my _ l r
    exact False.elim (e ⟨y,my,by grind⟩)
  | succ n ih =>
    obtain ⟨points,len,sub,cover⟩ := ih (low+w)
    have high : low+((n+1:Nat):Rat)*w = low+w+(n:Rat)*w := by rw [Rat.natCast_add]; grind
    by_cases e : ∃ z ∈ xs, low ≤ 2*I.d a z ∧ 2*I.d a z ≤ low+w
    · obtain ⟨z,m,l,r⟩ := e
      refine ⟨z::points,Nat.succ_le_succ len,List.cons_subset.mpr ⟨m,sub⟩,?_⟩
      intro y my close left right
      by_cases first : 2*I.d a y ≤ low+w
      · exact ⟨z,.head _,bin_width lim nn room m my (by grind) (by grind)⟩
      obtain ⟨v,p,d⟩ := cover y my close (by grind) (by grind)
      exact ⟨v,.tail _ p,d⟩
    refine ⟨points,Nat.le.step len,sub,?_⟩
    intro y my close left right
    have skip : ¬ 2*I.d a y ≤ low+w := fun h => e ⟨_,my,left,h⟩
    exact cover y my close (by grind) (by grind)

end Orienteering.Discount.Landmark
