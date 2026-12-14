import Orienteering.BandLinkedMerge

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

/-- The initial row and each later rise may use different
certificates. Chains of short ranges can be combined with individual
deletion bounds on the same multiplier grid. -/
def PatchedGrid (I : Instance V) (a x y : V) (R saving : Rat) (ds : Pairs V) :=
  let M := disk I x (beta R)
  let J := focused I x M
  let B := mark x y x y ds
  let m := ticks I.vertices.length
  let f := level J B x (zoneOf M B) ds (m+1)
  ((∃ vs, Covers J B (rowArcs J x B M ds m 0) vs ∧
    (regularOffer I J a x y B M ds m R saving 0 vs).fee ≤ 0) ∨
   (∃ vs φ c, let H := rowArcs J x B M ds m 0
    Covers J B H vs ∧ Pivot.Links J B H vs φ c ∧
    (ordinaryLink I J a x y B M ds m R saving 0 c).fee ≤ 0)) ∧
  ∀ l r, Consecutive (rates J B x m) l r →
    Joins (Available I J a x y B M ds m R saving l r) l (f l) (f r) ∨
    Patches I J a x y B M ds m R saving l r

theorem grid_success (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route x y xs) qs) (count : qs.length ≤ extra/2+1) :

    PatchedGrid I a x y R (targetSaving I a R x y xs) (requests x y qs) →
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
  · rcases good.1 with ⟨vs,rep,fee⟩|⟨vs,φ,c,rep,tree,fee⟩
    · apply regular_success sc rp nd sm lim sel count 0 0 (.head _) (.inl rfl) vs rep
      exact ⟨high,by rw [Rat.mul_zero,Rat.zero_mul,Rat.add_zero]; exact fee⟩
    apply base_success sc rp nd sm lim sel count 0 0 (.head _) (.inl rfl) vs rep tree
    exact ⟨high,by rw [Rat.mul_zero,Rat.zero_mul,Rat.add_zero]; exact fee⟩
  rcases good.2 l r pair with old|fix
  · obtain ⟨b,mem,pay⟩ := old.cover nn low high
    exact of_offer sc rp nd sm lim sel count l r pair b mem pay
  exact patched sc rp nd sm lim sel count l r pair low high fix
theorem original_grid {saving : Rat} (p : JoinsGrid I a x y R saving ds) :
    PatchedGrid I a x y R saving ds :=
  ⟨.inl p.1,fun l r adj => .inl (p.2 l r adj)⟩

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
