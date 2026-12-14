import Orienteering.BandCapture

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Growth.Completion.Restricted.Series.Landmarks Growth.Completion.Restricted.Series.Loops Transport
variable [DecidableEq V] {q E slots : Nat} {B W : Rat}
    {s : Scales slots (variationFactor q) E}

structure Row (V : Type) where
  pairs : List (V × V)
  x : V
  y : V
  walk : List V

def Represents (s : Scales slots (variationFactor q) E) (I : Instance V) (a : V)
    (R t H : Rat) (k : Nat) (ys : List V) (b : Row V) :=
  ∃ xs pre post l r, ys = pre ++ route b.x b.y xs ++ post ∧
    Border I a t l r b.x b.y xs pre post ∧
    Selection I a R (route b.x b.y xs) b.pairs ∧
    (∀ z ∈ route b.x b.y xs, Band.zone I a (margin R H k) b.pairs z = true) ∧
    (∀ f ∈ significant I a t ys, ∀ e ∈ b.pairs,
      Near I a R f e → f ∈ Grid.pairs (route b.x b.y xs)) ∧
    LocalWalk s I a R H k b.pairs b.x b.y xs b.walk

def need (R H : Rat) (k : Nat) := 2*((k:Rat)*Band.spacing R H k + 3*R + 2*reach R H k)

theorem compact_row (ep : 256 ≤ E) (pos : 0 < R) (room : 6*R < H)
    (cap : 2*k+1 ≤ slots) (wide : need R H k ≤ (settingFor q s.fineDepth R).width)
    (nd : vs.Nodup) (lim : Strip.Limited I a R vs)
    (light : AllLight I a R q s.fineDepth vs)
    (sub : List.IsInfix ys vs) (sm : Strip.Small I a R ys)
    (sel : Selection I a R ys qs) (size : qs.length ≤ k)
    (tight : Compact I a ((k:Rat)*Band.spacing R H k) qs) :
    Saving s I a R k t ys ∨
      ∃ b : Row V, b.pairs = qs ∧ Represents s I a R t H k ys b := by
  obtain ⟨e,me,f,mf,short,inside⟩ := tight
  let W := I.d a f.1 - I.d a e.1
  have range : ∀ z ∈ qs, I.d a e.1 ≤ I.d a z.1 ∧ I.d a z.1 ≤ I.d a e.1 + W := by
    intro z m
    have := inside z m
    unfold W
    grind
  have bound : 2*(W+3*R+2*reach R H k) ≤ (settingFor q s.fineDepth R).width := by
    unfold need at wide
    unfold W
    grind
  rcases surround (t:=t) ep pos (by grind : R < H) cap bound nd lim light sub sm sel
    (List.length_pos_of_mem me) size range with save|⟨l,r,x,y,xs,pre,post,eq,cl,cr,ll,rh,h,
      sel',center,_⟩
  · exact .inl save
  have seg : List.IsInfix (route x y xs) ys := ⟨pre,post,eq.symm⟩
  have localLim := sub_limit lim sub
  have rr : r ≤ I.d a f.1+R+reach R H k := by unfold W at rh; grind
  have keep := contains (Rat.le_of_lt pos) (sub_limit localLim seg) h ll rr me mf
  obtain ⟨w,wit⟩ := interpolate_mask ep pos cap nd lim light (seg.trans sub)
    (small_segment sm seg) center sel' size keep
  refine .inr ⟨⟨qs,x,y,w⟩,rfl,xs,pre,post,l,r,eq,h,sel',keep,?_,wit⟩
  intro z sig v m near
  exact capture room pos localLim eq h cl cr sel' m near sig

end Orienteering.Discount.Carve.Band
