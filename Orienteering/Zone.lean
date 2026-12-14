import Orienteering.WindowRouting

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}


/-- 'vet' can forbid discount claims at further terminals. 'near'
can impose a strict diameter bound on the blocks used in this zone. -/
structure Zone (V : Type) where
  allowed : V → Bool
  vet : V → Bool
  near : V → V → Bool

namespace Zone
variable {z : Zone V}

def acceptsBlock (I : Instance V) (z : Zone V) (b : Block V) :=
  I.vertices.all fun x => !b.mask x || (z.allowed x && z.vet x &&
    I.vertices.all fun y => !b.mask y || z.near x y)

def pool (I : Instance V) (z : Zone V) (fs : List (Frame V)) (qs : List (V × V)) :=
  (eligible fs qs).filter (acceptsBlock I z)

omit [DecidableEq V] in
theorem accepts_iff :
    acceptsBlock I z b ↔ ∀ x, b.mask x → z.allowed x ∧ z.vet x ∧ ∀ y, b.mask y → z.near x y := by
  unfold acceptsBlock
  rw [List.all_eq_true]
  constructor
  · intro h x m
    have r := h x (I.complete x)
    simp only [m,Bool.not_true,Bool.false_or,Bool.and_eq_true,List.all_eq_true] at r
    exact ⟨r.1.1,r.1.2,fun y n => by simpa [n] using r.2 y (I.complete y)⟩
  intro h x _
  cases m : b.mask x with
  | false => simp
  | true =>
    obtain ⟨k,g,u⟩ := h x m
    simp only [Bool.not_true,Bool.false_or,k,g,Bool.true_and,List.all_eq_true]
    intro y _
    cases n : b.mask y with
    | false => simp
    | true => simp [u y n]

omit [DecidableEq V] in
theorem smaller (h : acceptsBlock I z b) (sub : Within c b) : acceptsBlock I z c := by
  apply accepts_iff.mpr
  intro x m
  obtain ⟨k,l,r⟩ := accepts_iff.mp h x (sub _ m)
  exact ⟨k,l,fun y n => r y (sub y n)⟩

theorem positive (h : History I A lam fs s) (z : Zone V) (qs : List (V × V)) (e : V × V) :
    0 ≤ residual (metric I) (pool I z fs qs) e := by
  have le := skip_nonneg (xs := eligible fs qs) (acceptsBlock I z)
    (fun b => b.weight * crosses b e) (fun b _ => Rat.mul_nonneg b.pos
      (by unfold crosses; split <;> grind))
  have := reduced_pos h qs e
  unfold residual at *
  unfold pool; grind

theorem zero (h : History I A lam fs s) (m : b ∈ pool I z fs qs)
    (edge : (graph fs).edge x y) (mx : b.mask x) (my : b.mask y) :
    residual (metric I) (pool I z fs qs) (x,y) = 0 := by
  obtain ⟨mb,k⟩ := List.mem_filter.mp m
  have same : total (fun c => c.weight * crosses c (x,y)) (eligible fs qs) =
      total (fun c => c.weight * crosses c (x,y)) (pool I z fs qs) := by
    apply skip_zero
    intro c mc no
    have eq : c.mask x = c.mask y := by
      rcases eligible_nested h qs _ mc _ mb with l | r | a
      · exact False.elim (no (smaller k l))
      · exact (r _ mx).trans (r _ my).symm
      have := a.flip _ mx
      have := a.flip _ my
      grind
    simp [crosses,eq,Rat.mul_zero]
  unfold residual
  rw [← same]
  exact reduced_zero h mb edge mx my

end Zone

end Orienteering.Discount
