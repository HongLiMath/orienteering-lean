import Orienteering.BandCover

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

/-- A tree on marked vertices, given by adding one vertex at a time.
The comparison uses only the sum of its edge lengths. -/
inductive TreeCost (J : Instance V) (A : V → Bool) : List V → Rat → Prop
  | start (v : V) (fixed : A v) : TreeCost J A [v] 0
  | attach {v u : V} {vs : List V} {c : Rat} (tail : TreeCost J A vs c)
      (parent : u ∈ vs) (fixed : A v) : TreeCost J A (v::vs) (c+J.d u v)

omit [DecidableEq V] in
theorem TreeCost.fixed (p : TreeCost J A vs c) : ∀ w ∈ vs, A w := by
  induction p with
  | start v pin => exact fun w m => (List.mem_singleton.mp m).symm ▸ pin
  | attach _ _ pin ih => exact List.forall_mem_cons.mpr ⟨pin,ih⟩

open Classical

omit [DecidableEq V] in
private theorem block_join (D : Prune.Region V) (u v : V) (mem : u ∈ vs) :
    2*met (members (v::vs)) D + atPoint u D ≤
      2*met (members vs) D + atPoint v D + across u v D := by
  have expand : hits (members (v::vs)) D ↔ D v ∨ hits (members vs) D := by
    constructor
    · rintro ⟨w,m,h⟩
      rcases List.mem_cons.mp m with rfl|mw
      · exact .inl h
      exact .inr ⟨_,mw,h⟩
    rintro (h|⟨w,m,h⟩)
    · exact ⟨_,.head _,h⟩
    exact ⟨_,.tail _ m,h⟩
  have hit : D u → hits (members vs) D := fun h => ⟨_,mem,h⟩
  by_cases h : D u
  · by_cases j : D v <;> simp [met,atPoint,across,indicator,expand,hit h,h,j] <;> grind
  by_cases j : D v <;> by_cases k : hits (members vs) D <;>
    simp [met,atPoint,across,indicator,expand,h,j,k] <;> grind

theorem price_join (hist : History J A lam fs s) (pin : A u) (mem : u ∈ vs) (v : V) :
    2*prices fs (met (members (v::vs))) ≤ 2*prices fs (met (members vs)) + J.d u v := by
  have h := compare_sum _ _ (increments fs) (fun b _ =>
    Rat.mul_le_mul_of_nonneg_right (block_join (accepts b.mask) u v mem) b.pos)
  simp only [Rat.add_mul, Rat.mul_assoc] at h
  rw [add_sum,add_sum,add_sum,total_scale,total_scale,
    price_table hist,price_table hist,price_table hist,price_table hist,price_table hist,
    hist.vertex_price,hist.vertex_price,hist.clock pin] at h
  have := hist.age_le v
  have := hist.feasible u v
  grind

theorem TreeCost.bound (hist : History J A lam fs s) (p : TreeCost J A vs c) :
    2*(prices fs (met (members vs)) - time fs) ≤ c := by
  induction p with
  | start v f => rw [singleton_price hist f]; grind
  | @attach v u vs c tail m f ih =>
    have step := price_join hist (tail.fixed u m) m v
    grind

end Whole

end Orienteering.Discount.Carve.Band.Boundary
