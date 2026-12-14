import Orienteering.BitsRatio
import Orienteering.BitsDirection

namespace Orienteering.Bits

open DP Discount

variable {D b c j k n m : Nat} {x y t : Rat}
  {V E : Type} {es : List E} {ends : E → V × V} {d f w : E → Rat}
  {bs : List (Block V)} {r : Limit} {rs : List Limit}

theorem Scale.two (h : D ≤ 2^b) : Scale D (b+1) 2 := by
  have a := Scale.one h
  simpa only [show (1:Rat)+1 = 2 by grind] using a.add a

/-- A room is an arc slack or the difference between a block load
and two. Its rate is integral because it counts circulation entries. -/
theorem limits_bound (ds : D ≤ 2^b) (h : ∀ e ∈ es, Scale D b (w e))
    (g : ∀ e, Scale 1 c (d e)) (l : es.length ≤ n) (ends : E → V × V)
    (bs : List (Block V)) :
    ∀ r ∈ limits ends es bs w d, Scale D (b+n+2) r.room ∧ Scale 1 (c+n) r.rate := by
  intro r mem
  rcases (limits_mem _).mp mem with ((⟨e,me,rfl⟩ | ⟨e,me,rfl⟩) | ⟨q,_,rfl⟩)
  · exact ⟨(h e me).mono (by omega),(g e).neg.mono (by omega)⟩
  · exact ⟨((Scale.one ds).sub (h e me)).mono (by omega),(g e).mono (by omega)⟩
  · have load := (total_mass ends q h).mono (c := b+n+1) (by omega)
    have rate := (total_mass ends q (es := es) (w := d) (fun e _ => g e)).mono
      (c := c+n) (by omega)
    have two := (Scale.two ds).mono (c := b+n+1) (by omega)
    simp only [limitBlock]
    split
    · exact ⟨two.sub load,rate⟩
    · exact ⟨load.sub two,rate.neg⟩

theorem pivot_ratio {W : Type} [DecidableEq W] [DecidableEq E] {ports : E → W × W}
    (ds : D ≤ 2^b) (h : ∀ e ∈ es, Scale D b (w e)) (sz : es.length ≤ n)
    (dir : direction ports es w = some d) (ends : E → V × V) (f : E → Rat)
    (bs : List (Block V)) :
    Ratio D (b+n+2) (n*n+n)
      (Limit.step (limits ends es bs w (signed ends f es bs w d))) :=
  ratio_step (limits_bound ds h (signed_bound dir sz ends f bs) sz ends bs)

end Orienteering.Bits
