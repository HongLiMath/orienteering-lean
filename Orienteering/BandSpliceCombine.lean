import Orienteering.BandSpliceOffers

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

open Growth.Completion.Virtual
variable {H H' : Pairs V} {ls zs : List V} {o : V}

namespace Sweep

variable {q E extra : Nat} {sc : Scales (extra+3) (variationFactor q) E}

theorem of_offer (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route x y xs) qs) (count : qs.length ≤ extra/2+1) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y qs
    let B := mark x y x y ds
    let m := ticks I.vertices.length

    ∀ l r, Consecutive (rates J B x m) l r →
    ∀ b, Available I J a x y B M ds m R (targetSaving I a R x y xs) l r b →
      b.pays l (reward I x y xs) → Success sc I a R x y xs := by
  intro M J ds B m l r pair b offer pays
  rcases offer with ⟨vs,rep,rfl⟩|⟨u,pin,vs,rep,p,mp,d,md,rfl⟩
  · exact regular_success sc rp nd sm lim sel count l r (ends pair).2 (.inr pair) vs rep pays
  obtain ⟨w,mw,re,len⟩ := view_route sc rp nd sm lim sel count l r pair u pin vs rep p mp d md
  refine ⟨w,mw,afford rp ?_,Rat.le_trans pays.1 re⟩
  have fee := pays.2
  simp only [viewOffer] at fee
  grind

/-- A finite sequence of joins between reward ranges. The test at a
join uses the upper reward reached so far, never the unknown quota. -/
inductive Joins (P : Offer → Prop) (l : Rat) : Rat → Rat → Prop
  | stop {lo hi : Rat} (h : hi ≤ lo) : Joins P l lo hi
  | step {lo hi : Rat} {b : Offer} (mem : P b) (pay : b.pays l lo)
      (rest : Joins P l b.upper hi) : Joins P l lo hi

theorem Joins.cover {P : Offer → Prop} {lo hi t : Rat} (h : Joins P l lo hi)
    (nn : 0 ≤ l) (low : lo < t) (high : t ≤ hi) :
    ∃ b, P b ∧ b.pays l t := by
  induction h with
  | stop h => grind
  | @step lo hi b mem pay rest ih =>
    by_cases cond : t ≤ b.upper
    · have le := Rat.mul_le_mul_of_nonneg_left (show b.base-t ≤ b.base-lo by grind)
        (show 0 ≤ 4*l from Rat.mul_nonneg (by decide) nn)
      have bnd := pay.2
      exact ⟨b,mem,cond,by grind⟩
    exact ih (by grind) high

/-- A row test using only the instance, demands, projection and the
saving required of this call. It does not include the comparison prize,
its vertices, its length, any comparison flow, or a proposed output. -/
def JoinsGrid (I : Instance V) (a x y : V) (R saving : Rat) (ds : Pairs V) :=
  let M := disk I x (beta R)
  let J := focused I x M
  let B := mark x y x y ds
  let m := ticks I.vertices.length
  let f := level J B x (zoneOf M B) ds (m+1)
  (∃ vs, Covers J B (rowArcs J x B M ds m 0) vs ∧
    (regularOffer I J a x y B M ds m R saving 0 vs).fee ≤ 0) ∧
  ∀ l r, Consecutive (rates J B x m) l r →
    Joins (Available I J a x y B M ds m R saving l r) l (f l) (f r)

theorem joined (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route x y xs) qs) (count : qs.length ≤ extra/2+1) :

    JoinsGrid I a x y R (targetSaving I a R x y xs) (requests x y qs) →
    Success sc I a R x y xs := by
  intro good
  let M := disk I x (beta R)
  let J := focused I x M
  let ds := requests x y qs
  let B := mark x y x y ds
  let Z := zoneOf M B
  let m := ticks I.vertices.length
  have all := on_disk nd (Rat.le_of_lt rp) sm lim
  have eq : value J (route x y xs) = reward I x y xs := focused_reward I x y xs all
  have rise := bracket J (mark_start x y x y ds) Z ds (m+1) m (route x y xs)
  dsimp only at rise
  rw [eq] at rise
  rcases rise with high|⟨l,r,pair,nn,_,low,high⟩
  · obtain ⟨vs,rep,fee⟩ := good.1
    apply regular_success sc rp nd sm lim sel count 0 0 (.head _) (.inl rfl) vs rep
    exact ⟨high,by rw [Rat.mul_zero,Rat.zero_mul,Rat.add_zero]; exact fee⟩
  obtain ⟨b,mem,pay⟩ := (good.2 l r pair).cover nn low high
  exact of_offer sc rp nd sm lim sel count l r pair b mem pay

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
