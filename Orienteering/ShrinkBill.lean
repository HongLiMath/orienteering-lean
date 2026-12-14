import Orienteering.ShrinkFlow
import Orienteering.WireIntegral

namespace Orienteering.Discount

open DP Growth
variable {V E : Type} [DecidableEq V] [DecidableEq E] {u v x y : V}
  {a e : E} {es ds : List E} {ends : E → V × V} {w d f : E → Rat}
  {t s : Rat}

variable {all bs top : List (Block V)} {b c r : Block V} {I : Instance V}
  {qs : List (V × V)} {io : Bool}

omit [DecidableEq E] [DecidableEq V]


theorem penalty_nonneg (b : Block V) (t : Rat) : 0 ≤ penalty b t := by
  unfold penalty
  split
  · exact Rat.le_refl
  exact Rat.mul_nonneg b.pos (by grind)

theorem shrink_mass (nest : Nesting all bs top) (lam : Nested all)
    (m : r ∈ bs) (mb : b ∈ bs.filter (keep I r)) (ends : E → V × V) (es : List E) (w : E → Rat) :
    mass ends es w b = mass ends (es.filter (external ends r)) w b := by
  apply skip_zero
  intro e _ bad
  obtain ⟨l,u⟩ := internal bad
  obtain ⟨bc,k⟩ := List.mem_filter.mp mb
  simp [crosses,lam.no_cut (nest.live m) (nest.live bc) k l u,Rat.mul_zero]

theorem shrink_bill (nest : Nesting all bs top) (lam : Nested all) (m : r ∈ bs)
    (box : boxed es w) (pos : ∀ e ∈ es, 0 ≤ f e) (ends : E → V × V) (I : Instance V) :
    bill ends f (es.filter (external ends r)) (bs.filter (keep I r)) w ≤ bill ends f es bs w := by
  have first := skip_nonneg (xs := es) (external ends r) (fun e => w e * f e)
    (fun e k => Rat.mul_nonneg (box _ k).1 (pos _ k))
  have rest := skip_nonneg (xs := bs) (keep I r) (fun b => penalty b (mass ends es w b))
    (fun _ _ => penalty_nonneg ..)
  have eq := congr_total (bs.filter (keep I r))
    (fun b mb => congrArg (penalty b) (shrink_mass nest lam m mb ends es w))
  unfold bill
  rw [← eq]
  grind

theorem free_shrink (es : List E) (w : E → Rat) (p : E → Bool) :
    freeCount (es.filter p) w ≤ freeCount es w := by
  have eq : (es.filter p).filter (openArc w) = (es.filter (openArc w)).filter p := by
    simp only [List.filter_filter,Bool.and_comm]
  unfold freeCount; rw [eq]
  exact List.length_filter_le ..

end Orienteering.Discount
