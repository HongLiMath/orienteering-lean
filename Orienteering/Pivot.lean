import Orienteering.PivotPrice
import Orienteering.PivotProgress

namespace Orienteering.Discount

open DP Growth
variable {V E : Type} [DecidableEq V] [DecidableEq E] {u v x y : V}
  {a e : E} {es ds : List E} {ends : E → V × V} {w d f : E → Rat}
  {t s : Rat}

variable {bs : List (Block V)} {b : Block V} {W : Type} [DecidableEq W] {ports : E → W × W}

omit [DecidableEq V]


def signed (ends : E → V × V) (f : E → Rat) (es : List E) (bs : List (Block V)) (w d : E → Rat) :=
  if rate ends f es bs w d ≤ 0 then d else reverseRate d

def pivot (ends : E → V × V) (f : E → Rat) (es : List E) (bs : List (Block V)) (w d : E → Rat) :=
  let g := signed ends f es bs w d
  advance w g (Limit.step (limits ends es bs w g))

omit [DecidableEq E] in
theorem signed_spec (ends : E → V × V) (f : E → Rat) (bs : List (Block V))
    (bal : ∀ x, net ports es d x = 0) (sup : supported es w d) :
    let g := signed ends f es bs w d
    rate ends f es bs w g ≤ 0 ∧ (∀ x, net ports es g x = 0) ∧ supported es w g := by
  unfold signed
  split
  · next h => exact ⟨h,bal,sup⟩
  next h =>
    refine ⟨by rw [rate_reverse]; grind,?_,?_,?_⟩
    · intro x
      have eq : net ports es (reverseRate d) x = -net ports es d x := by
        unfold net reverseRate
        clear bal sup h
        induction es <;> simp only [total] <;> grind
      rw [eq,bal]; grind
    · intro e m nz
      apply sup.1 _ m
      unfold reverseRate at nz
      grind
    obtain ⟨e,m,nz⟩ := sup.2
    exact ⟨e,m,by unfold reverseRate; grind⟩

theorem pivot_spec (ends : E → V × V) (f : E → Rat) (bs : List (Block V))
    (nd : es.Nodup) (box : boxed es w) (dir : direction ports es w = some d) :
    let w' := pivot ends f es bs w d
    boxed es w' ∧ (∀ x, net ports es w' x = net ports es w x) ∧
      bill ends f es bs w' ≤ bill ends f es bs w ∧
      freeCount es w' ≤ freeCount es w ∧
      (freeCount es w' < freeCount es w ∨ ∃ b ∈ bs, mass ends es w' b = 2) := by
  obtain ⟨bal,sup⟩ := direction_sound nd dir
  obtain ⟨down,zero,support⟩ := signed_spec ends f bs bal sup
  let g := signed ends f es bs w d
  let rs := limits ends es bs w g
  obtain ⟨lo,safe,hit⟩ := Limit.spec (rs := rs) (limits_ok box) (limits_finite support)
  refine ⟨safe_box safe,?_,?_,?_,hit_progress support hit⟩
  · intro x
    change net ports es (fun e => w e + Limit.step rs * g e) x = _
    rw [net_add,show net ports es g x = 0 from zero x]; grind
  · change bill ends f es bs (advance w g (Limit.step rs)) ≤ _
    rw [bill_advance f safe]
    have := Rat.mul_nonneg lo (show 0 ≤ -rate ends f es bs w g by unfold g; grind)
    grind
  · change freeCount es (advance w g (Limit.step rs)) ≤ freeCount es w
    unfold freeCount
    rw [free_sub support]
    exact List.length_filter_le ..

end Orienteering.Discount
