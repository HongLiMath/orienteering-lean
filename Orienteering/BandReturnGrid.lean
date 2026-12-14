import Orienteering.BandReturnPay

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
variable {φ ψ : Prune.Region V → Rat} {C : Rat}
variable {q E extra : Nat} {sc : Scales (extra+3) (variationFactor q) E}
def ReturnGrid (I : Instance V) (a x y : V) (R saving : Rat) (ds : Pairs V) :=
  let M := disk I x (beta R)
  let J := focused I x M
  let B := mark x y x y ds
  let m := ticks I.vertices.length
  let f := level J B x (zoneOf M B) ds (m+1)
  ((∃ vs, Covers J B (rowArcs J x B M ds m 0) vs ∧
    (regularOffer I J a x y B M ds m R saving 0 vs).fee ≤ 0) ∨
   (∃ vs φ c, let H := rowArcs J x B M ds m 0
    Covers J B H vs ∧ Pivot.Links J B H vs φ c ∧
    (ordinaryLink I J a x y B M ds m R saving 0 c).fee ≤ 0) ∨
   (∃ vs φ c, let H := rowArcs J x B M ds m 0
    Covers J B H vs ∧ Pivot.Links J B H vs φ c ∧
    ∃ b, Floor I J x y B M ds m R 0 b ∧
      rightBound I J x y B M ds m 0 vs c + (I.d a y - I.d a x) + saving ≤ 2*b) ∨
   Early I a x y R (f 0)) ∧
  ∀ l r, Consecutive (rates J B x m) l r →
    Early I a x y R (f r) ∨
    ReturnsPay I J a x y B M ds m R saving l r ∨
    Joins (Available I J a x y B M ds m R saving l r) l (f l) (f r) ∨
    Patches I J a x y B M ds m R saving l r ∨ Financed I J a x y B M ds m R saving l r

theorem return_success (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (geom : 4*(I.d a y-I.d a x) ≤ 2*length I x y xs + R)
    (far : ∃ z ∈ route x y xs, 6*R < I.d x z)
    (sel : Selection I a R (route x y xs) qs) (count : qs.length ≤ extra/2+1) :

    ReturnGrid I a x y R (targetSaving I a R x y xs) (requests x y qs) →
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
  · rcases good.1 with ⟨vs,rep,fee⟩|⟨vs,φ,c,rep,tree,fee⟩|⟨vs,φ,c,rep,tree,b,lb,ub⟩|easy
    · apply regular_success sc rp nd sm lim sel count 0 0 (.head _) (.inl rfl) vs rep
      exact ⟨high,by rw [Rat.mul_zero,Rat.zero_mul,Rat.add_zero]; exact fee⟩
    · apply base_success sc rp nd sm lim sel count 0 0 (.head _) (.inl rfl) vs rep tree
      exact ⟨high,by rw [Rat.mul_zero,Rat.zero_mul,Rat.add_zero]; exact fee⟩
    · obtain ⟨w,mw,re,len⟩ := right_bound sc rp nd sm lim sel count 0 (.head _) vs rep tree
      have le := floor_sound rp nd sm lim sel 0 (Program.value_nonneg I (route x y xs)) b lb
      exact ⟨w,mw,afford rp (by grind),Rat.le_trans high re⟩
    exact early_success sc rp nd sm lim geom far easy high
  rcases good.2 l r pair with easy|ret|old|fix|new
  · exact early_success sc rp nd sm lim geom far easy high
  · exact returns_pay sc rp nd sm lim geom far sel count l r pair low high ret
  · obtain ⟨b,mem,pay⟩ := old.cover nn low high
    exact of_offer sc rp nd sm lim sel count l r pair b mem pay
  · exact patched sc rp nd sm lim sel count l r pair low high fix
  exact financed sc rp nd sm lim sel count l r pair low high new


theorem of_dual {saving : Rat} (h : DualGrid I a x y R saving ds) :
    ReturnGrid I a x y R saving ds := by
  constructor
  · exact h.1.imp_right (fun e => e.imp_right Or.inl)
  intro l r pair
  exact .inr (.inr (h.2 l r pair))

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
