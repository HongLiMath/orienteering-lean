import Orienteering.BandReturnGrid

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
open Program Growth.Completion.Restricted.Series.Landmarks

omit [DecidableEq V] in
theorem far_six (rp : 0 < R) (far : ∃ z ∈ route x y xs,
    (settingFor radiusFactor chosen.fineDepth R).width < I.d x z) :
    ∃ z ∈ route x y xs, 6*R < I.d x z := by
  obtain ⟨z,m,gt⟩ := far
  have le : 6 ≤ radiusFactor + 1 := by decide
  have mul := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le) (Rat.le_of_lt rp)
  have b : 6*R ≤ (settingFor radiusFactor chosen.fineDepth R).width := mul
  exact ⟨z,m,by grind⟩

def ReturnAccounts (I : Instance V) :=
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
    ∃ qs ∈ choices J (extraSlots/2+1), Selection J a R (route x y xs) qs ∧
      qs.length ≤ extraSlots/2+1 ∧
      ReturnGrid J a x y R (targetSaving J a R x y xs) (requests x y qs)

theorem return_exclude (h : ReturnAccounts I) : ¬ Pending I := by
  rintro ⟨a,b,ne,o,nd,back,R,rad,light,_,x,y,xs,i,j,seg,sm,small,stuck,nest,inside,fail,_⟩
  obtain ⟨qs,_,sel,count,paid⟩ := h a b ne o nd back R rad light x y xs i j
    seg sm small stuck nest inside fail.1
  have pos := (Grid.Maximum.guessed I rad).2
  let J := Cuts.muted I (Scales.regionMask I a i j)
  have geo := Returns.blocked_bound (I:=J) (a:=a) (x:=x) (y:=y) (xs:=xs)
    (R:=R) stuck (Rat.le_of_lt pos) (fun _ => Rat.le_refl)
  obtain ⟨w,m,cost,gain⟩ := return_success chosen pos (nd.sublist seg.sublist) (muted_small sm _)
    (sub_limit rad.bound seg) geo (far_six (I:=J) pos fail.1) sel count paid
  exact Rat.not_le.mpr (fail.2.2.2 w m cost) gain

theorem return_records (h : ReturnAccounts I) : Program.Records I (engine I) (Grid.size I) :=
  (records_or_pending I).resolve_right (return_exclude h)

theorem return_guarantee (h : ReturnAccounts I) (metric : ∀ x y, x ≠ y → 0 < I.d x y)
    (a b : V) (B : Rat) (hB : I.d a b ≤ B) :
    length I a b (search I a b B) ≤ B ∧
    optimum I a b B ≤ 2 * reward I a b (search I a b B) :=
  Program.main_of_records I _ _ metric (Nat.le_refl _) (return_records h) a b B hB

theorem from_dual (old : DualAccounts I) : ReturnAccounts I := by
  intro a b ne o nd back R rad light x y xs i j seg sm small stuck nest inside far
  obtain ⟨qs,m,sel,n,ok⟩ := old a b ne o nd back R rad light x y xs i j
    seg sm small stuck nest inside far
  exact ⟨qs,m,sel,n,of_dual ok⟩



end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
