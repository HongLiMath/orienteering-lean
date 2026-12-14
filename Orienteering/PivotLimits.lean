import Orienteering.StepLimit

namespace Orienteering.Discount

open DP Growth
variable {V E : Type} [DecidableEq V] [DecidableEq E] {u v x y : V}
  {a e : E} {es ds : List E} {ends : E → V × V} {w d f : E → Rat}
  {t s : Rat}

variable {bs : List (Block V)} {b : Block V} {W : Type} [DecidableEq W] {ports : E → W × W}

omit [DecidableEq E] [DecidableEq V] [DecidableEq W]


def mass (ends : E → V × V) (es : List E) (w : E → Rat) (b : Block V) :=
  total (fun e => w e * crosses b (ends e)) es

def advance (w d : E → Rat) (t : Rat) (e : E) := w e + t*d e

theorem mass_advance (ends : E → V × V) (es : List E) (w d : E → Rat) (t : Rat) (b : Block V) :
    mass ends es (advance w d t) b = mass ends es w b + t*mass ends es d b := by
  unfold mass advance
  induction es <;> simp only [total] <;> grind

/-- Stop when some arc reaches a bound or a block has exactly
two units of traffic. In between, the objective is affine. -/
def limitBlock (ends : E → V × V) (es : List E) (w d : E → Rat) (b : Block V) : Limit :=
  let m := mass ends es w b
  let r := mass ends es d b
  if m ≤ 2 then ⟨2-m,r⟩ else ⟨m-2,-r⟩

def limits (ends : E → V × V) (es : List E) (bs : List (Block V)) (w d : E → Rat) :=
  es.map (fun e => Limit.mk (w e) (-(d e))) ++
    es.map (fun e => Limit.mk (1-w e) (d e)) ++ bs.map (limitBlock ends es w d)

theorem limits_mem (r : Limit) :
    r ∈ limits ends es bs w d ↔
      ((∃ e ∈ es, Limit.mk (w e) (-(d e)) = r) ∨
       (∃ e ∈ es, Limit.mk (1-w e) (d e) = r)) ∨
       ∃ b ∈ bs, limitBlock ends es w d b = r := by
  simp only [limits,List.mem_append,List.mem_map]

theorem limits_ok (box : boxed es w) :
    ∀ r ∈ limits ends es bs w d, 0 ≤ r.room := by
  intro r m
  rcases (limits_mem _).mp m with ((⟨e,me,rfl⟩ | ⟨e,me,rfl⟩) | ⟨b,mb,rfl⟩)
  · exact (box e me).1
  · have := (box e me).2; dsimp only; grind
  · unfold limitBlock; dsimp only; split <;> dsimp only <;> grind

theorem limits_finite (sup : supported es w d) :
    ∃ r ∈ limits ends es bs w d, 0 < r.rate := by
  obtain ⟨e,m,nz⟩ := sup.2
  by_cases h : 0 < d e
  · exact ⟨_,(limits_mem _).mpr (.inl (.inr ⟨e,m,rfl⟩)),h⟩
  exact ⟨_,(limits_mem _).mpr (.inl (.inl ⟨e,m,rfl⟩)),show 0 < -d e by grind⟩

theorem safe_box (h : Limit.safe (limits ends es bs w d) t) :
    boxed es (advance w d t) := by
  intro e m
  have lo : t * (-d e) ≤ w e := h _ ((limits_mem _).mpr (.inl (.inl ⟨e,m,rfl⟩)))
  have hi : t * d e ≤ 1-w e := h _ ((limits_mem _).mpr (.inl (.inr ⟨e,m,rfl⟩)))
  unfold advance; grind

theorem safe_side (h : Limit.safe (limits ends es bs w d) t) (mb : b ∈ bs) :
    if mass ends es w b ≤ 2 then mass ends es (advance w d t) b ≤ 2
    else 2 ≤ mass ends es (advance w d t) b := by
  have bound := h _ ((limits_mem _).mpr (.inr ⟨b,mb,rfl⟩))
  rw [mass_advance]
  simp only [limitBlock] at bound
  split at bound <;> dsimp only at bound <;> split <;> grind

end Orienteering.Discount
