import Orienteering.PaidPrefix

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}

namespace Reserve
variable {g t : Rat} {pack : List (Block V)} {u v : V} {base : V → Bool} {q : Trip V}


def uses (q : Trip V) (c : Block V) := decide (0 < load c q.arcs)
def credit (fs : List (Frame V)) (q : Trip V) := (increments fs).filter (uses q)

theorem Paid.below (h : Paid I fs g t base b q) (nest : Nested (increments fs))
    (m : b ∈ increments fs) (mc : c ∈ credit fs q) :
    Within c b ∧ ¬Within b c ∧ touches c q.arcs := by
  obtain ⟨k,cross⟩ := List.mem_filter.mp mc
  obtain ⟨e,me,neq⟩ := Batch.actual_crossing (b := c) (es := q.arcs) (of_decide_eq_true cross)
  obtain ⟨l,r⟩ := h.inside e me
  have no : ¬Within b c := fun sub => neq ((sub _ l).trans (sub _ r).symm)
  have sub : Within c b := by
    rcases nest _ m _ k with bad | yes | sep
    · contradiction
    · exact yes
    have := sep _ l
    have := sep _ r
    grind
  exact ⟨sub,no,List.any_eq_true.mpr ⟨e,me,by grind⟩⟩

theorem Paid.refund (h : Paid I fs g t base b q) :
    total (metric I) q.arcs ≤ 2 * total Block.weight (credit fs q) := by
  rw [h.paid,credit,← total_scale,Batch.sum_filter]
  apply Prune.Path.compare_sum
  intro c m
  have le := h.cap c m
  unfold uses
  split
  · have := Rat.mul_le_mul_of_nonneg_left le c.pos; grind
  next no =>
    have z := Rat.not_lt.mp (fun k => no (decide_eq_true k))
    have := Rat.mul_le_mul_of_nonneg_left z c.pos
    grind

theorem Paid.separate {p : Trip V} (u : Paid I fs g t base b q) (v : Paid I fs g t base c p)
    (nest : Nested (increments fs)) (apart : Separate b c)
    (mb : b ∈ increments fs) (mc : c ∈ increments fs) :
    ∀ a ∈ credit fs q, ∀ d ∈ credit fs p, Separate a d := by
  intro a ha d hd x h k
  exact apart x ((u.below nest mb ha).1 x h) ((v.below nest mc hd).1 x k)


end Reserve

end Orienteering.Discount
