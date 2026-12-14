import Orienteering.GrowthSum

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

def clip (K z : Rat) : Rat :=
  if z ≤ 0 then 0 else if K ≤ z then K else z

theorem clip_ok {K : Rat} (pos : 0 ≤ K) (z : Rat) :
    0 ≤ clip K z ∧ clip K z ≤ K := by
  unfold clip; split <;> (try split) <;> grind

theorem clip_dist {K u : Rat} (lo : 0 ≤ u) (hi : u ≤ K) (z : Rat) :
    (u - clip K z)*(u - clip K z) ≤ (u-z)*(u-z) := by
  unfold clip
  split
  · next h =>
    have := Rat.mul_nonneg (show 0 ≤ -z by grind) (show 0 ≤ 2*u-z by grind)
    grind
  split
  · next h =>
    have := Rat.mul_nonneg (show 0 ≤ z-K by grind) (show 0 ≤ K+z-2*u by grind)
    grind
  exact Rat.le_refl

/-- A binary mask represents a discounted block. The rate is scaled
by K to avoid division during the updates. -/
structure Block (V : Type) where
  mask : V → Bool
  weight : Rat
  pos : 0 ≤ weight

abbrev Prices (V : Type) := List (Block V × Rat)

def crosses (b : Block V) (e : V × V) : Rat := if b.mask e.1 = b.mask e.2 then 0 else 1

def load (b : Block V) (es : List (V × V)) := total (crosses b) es

def shift (b : Block V) (es : List (V × V)) := load b es - 2

def update (K : Rat) (es : List (V × V)) (ps : Prices V) :=
  ps.map fun p => (p.1,clip K (p.2 + shift p.1 es))

def valid (K : Rat) (ps : Prices V) := ∀ p ∈ ps, 0 ≤ p.2 ∧ p.2 ≤ K

variable {K G : Rat} {ps : Prices V} {b : Block V} {u : Block V → Rat}

omit [DecidableEq V] in
theorem update_valid (pos : 0 ≤ K) (ps : Prices V) (es : List (V × V)) :
    valid K (update K es ps) := by
  intro p m
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp m
  exact clip_ok pos _

omit [DecidableEq V] in
theorem weights_unchanged (K : Rat) (ps : Prices V) (es : List (V × V)) :
    (update K es ps).map Prod.fst = ps.map Prod.fst := by
  simp [update,Function.comp_def]

omit [DecidableEq V] in
theorem load_range (b : Block V) (es : List (V × V)) :
    0 ≤ load b es ∧ load b es ≤ (es.length : Rat) := by
  unfold load
  induction es with
  | nil => exact ⟨Rat.le_refl,Rat.le_refl⟩
  | cons p es ih =>
    rw [total,List.length_cons,Rat.natCast_add,crosses]
    split <;> grind

omit [DecidableEq V] in
theorem one_update (b : Block V) (es : List (V × V)) (t : Rat)
    (lo : 0 ≤ u b) (hi : u b ≤ K) (steps : (es.length : Rat) + 2 ≤ G) :
    2 * b.weight * ((u b - t) * shift b es) +
      b.weight * ((u b - clip K (t + shift b es)) * (u b - clip K (t + shift b es))) ≤
    b.weight * ((u b - t) * (u b - t)) + b.weight * (G*G) := by
  have dist := clip_dist lo hi (t + shift b es)
  have range := load_range b es
  have a : 0 ≤ G - shift b es := by unfold shift; grind
  have c : 0 ≤ G + shift b es := by unfold shift; grind
  have sq := Rat.mul_nonneg a c
  have all := Rat.mul_le_mul_of_nonneg_left dist b.pos
  have diff := Rat.mul_nonneg b.pos sq
  grind

end Orienteering.Discount
