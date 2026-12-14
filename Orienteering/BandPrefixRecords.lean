import Orienteering.BandPrefixPaid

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
variable {F G : Pairs V} {front back : List V} {goal : Rat}
namespace Prefix
variable {entry : Rat × Rat} {quotes : List (Rat × Rat)}
open Program Growth.Completion.Restricted.Series.Landmarks

/-- The outstanding estimate is restricted to comparisons outside
the range already covered by the input table. -/
def Residual (I : Instance V) :=
  ∀ a b, a ≠ b → ∀ o, (route a b o).Nodup → ¬ Grid.Forward I a a b o →
  ∀ R, Grid.Maximum I a (Grid.pairs (route a b o)) R →
    AllLight I a R radiusFactor chosen.fineDepth (route a b o) →
  ∀ x y xs i j, List.IsInfix (route x y xs) (route a b o) →
    Strip.Small I a R (route x y xs) →
    (¬ Strip.Limited I a (Scales.outside R) (route x y xs)) →
    (¬ Scales.CanSeparate I a R (route x y xs)) →
    Strip.past I a i ⊆ Strip.past I a j → Strip.Inside I a i j (route x y xs) →
    (∃ z ∈ route x y xs, (settingFor radiusFactor chosen.fineDepth R).width < I.d x z) →
    let J := Cuts.muted I (Scales.regionMask I a i j)
    ceiling J a R x y < reward J x y xs →
    ∃ qs ∈ choices J (extraSlots/2+1), Selection J a R (route x y xs) qs ∧
      qs.length ≤ extraSlots/2+1 ∧
      ReturnGrid J a x y R (targetSaving J a R x y xs) (requests x y qs)


theorem residual_of_return (old : ReturnAccounts I) : Residual I := by
  intro a b ne o nd back R rad light x y xs i j seg sm small stuck nest inside far _ _
  exact old a b ne o nd back R rad light x y xs i j seg sm small stuck nest inside far

theorem exclude (h : Residual I) : ¬ Pending I := by
  rintro ⟨a,b,ne,o,nd,back,R,rad,light,_,x,y,xs,i,j,seg,sm,small,stuck,nest,inside,fail,_⟩
  have pos := (Grid.Maximum.guessed I rad).2
  let J := Cuts.muted I (Scales.regionMask I a i j)
  have far := far_six (I:=J) pos fail.1
  have lim : Strip.Limited J a R (route x y xs) := sub_limit rad.bound seg
  have size : Strip.Small J a R (route x y xs) := muted_small sm _
  obtain ⟨w,mw,gain,cost⟩ := uniform chosen pos (nd.sublist seg.sublist) size lim far
  have lt {u v w : Rat} (a : u ≤ v) (b : v < w) : u < w := by grind
  have outside : ceiling J a R x y < reward J x y xs :=
    lt gain (fail.2.2.2 w mw (cost xs stuck))
  obtain ⟨qs,_,sel,count,paid⟩ := h a b ne o nd back R rad light x y xs i j
    seg sm small stuck nest inside fail.1 outside
  have geo := Returns.blocked_bound (I:=J) (a:=a) (x:=x) (y:=y) (xs:=xs)
    (R:=R) stuck (Rat.le_of_lt pos) (fun _ => Rat.le_refl)
  obtain ⟨v,m,c,high⟩ := return_success chosen pos (nd.sublist seg.sublist) size lim geo far sel count paid
  exact Rat.not_le.mpr (fail.2.2.2 v m c) high

theorem records (h : Residual I) : Program.Records I (engine I) (Grid.size I) :=
  (records_or_pending I).resolve_right (exclude h)

theorem performance (h : Residual I) (metric : ∀ x y, x ≠ y → 0 < I.d x y)
    (a b : V) (B : Rat) (hB : I.d a b ≤ B) :
    length I a b (search I a b B) ≤ B ∧
    optimum I a b B ≤ 2 * reward I a b (search I a b B) :=
  Program.main_of_records I _ _ metric (Nat.le_refl _) (records h) a b B hB

end Prefix
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
