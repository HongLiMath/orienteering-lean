import Orienteering.RefineOriginal

namespace Orienteering.Refine
open Growth Prune Prune.Trim Growth.Cuts
variable {V : Type} {I : Instance V} {x y z v w : V} {xs ys vs : List V}
  {n k m : Nat} {t r s : Rat}

open Growth.Completion.Restricted.Series.Loops


def samples (I : Instance V) (n k : Nat) :=
  words (all I n) (k+1)

def landmarks (I : Instance V) (k : Nat) :=
  words I.vertices (2*k+1)

def Light (I : Instance V) (n k : Nat) (t : Rat) (x : V) (xs : List V) :=
  let J := subdivide I n
  let path := Sum.inl x :: expand n x xs
  ∃ vs ∈ samples I n k, vs.Sublist path ∧ Chains J t vs ∧ ∀ z ∈ path, Nearby J t vs z

def Heavy (I : Instance V) (k : Nat) (t : Rat) (x : V) (xs : List V) :=
  ∃ vs ∈ landmarks I k, vs.Sublist (x::xs) ∧ (k:Rat)*t ≤ Strip.along I.d vs

theorem choose_sample (k : Nat) (nn : 0 ≤ t) (h : Fine I (((n+1:Nat):Rat)*t) x xs) :
    Light I n k t x xs ∨ Heavy I k t x xs := by
  let J := subdivide I n
  let ps := expand n x xs
  let ls := nextSamples J t (.inl x) ps
  have short := expand_fine h
  obtain ⟨sub,sep⟩ := greedy_order J t (.inl x) ps
  by_cases sz : ls.length ≤ k
  · left
    exact ⟨.inl x::ls,word_mem _ _ _ (all_mem I n) (Nat.succ_le_succ sz),sub.cons₂ _,
      chain_sweep nn short,covers_sweep nn _ _⟩
  right
  have e : (ls.take k).length = k := by rw [List.length_take]; omega
  have low : ((ls.take k).length:Rat)*t ≤ Strip.along J.d (.inl x::ls.take k) :=
    variation_lower (far_take sep k)
  obtain ⟨ys,m,len,upper⟩ := original_sample I ((List.take_sublist k ls).trans sub)
  rw [e] at low len
  exact ⟨x::ys,word_mem _ _ _ I.complete (Nat.succ_le_succ len),m.cons₂ _,Rat.le_trans low upper⟩

theorem strip_fine {a : V} {R : Rat} (pos : 0 ≤ R)
    (limited : Strip.Limited I a R (x::xs)) (small : Strip.Small I a R (x::xs))
    (size : 12*R ≤ r) : Fine I r x xs := by
  induction xs generalizing x with
  | nil => trivial
  | cons y ys ih =>
    have edge : (x,y) ∈ Grid.pairs (x::y::ys) := List.mem_append.mpr
      (.inl (List.mem_map.mpr ⟨_,.head _,rfl⟩))
    have := (Grid.projection I (a := a) (x := x) (y := y) pos (limited _ edge)).2
    have := small.1
    exact ⟨by grind,ih (fun z m => limited z (List.mem_append.mpr (.inr m))) small.2⟩

/-- The large-variation alternative uses only original vertices. -/
theorem strip_samples {a : V} {R : Rat} (k : Nat) (pos : 0 ≤ R)
    (limited : Strip.Limited I a R (x::xs)) (small : Strip.Small I a R (x::xs))
    (nn : 0 ≤ t) (size : 12*R ≤ ((n+1:Nat):Rat)*t) :
    Light I n k t x xs ∨ Heavy I k t x xs :=
  choose_sample k nn (strip_fine pos limited small size)

end Orienteering.Refine
