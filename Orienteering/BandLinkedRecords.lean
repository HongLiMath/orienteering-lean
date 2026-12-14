import Orienteering.BandLinkedGrid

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

theorem of_tree (h : TreeCost J A vs c) (H : Pairs V) : ∃ φ, Pivot.Links J A H vs φ c := by
  induction h with
  | start v f => exact ⟨_,.start v f⟩
  | @attach v u vs c tail prev pin ih =>
    obtain ⟨φ,p⟩ := ih
    have t := Pivot.Links.add (u:=u) p prev rfl pin
    rw [show Pivot.link A u (J.d v u) = J.d u v by
      rw [Pivot.link,if_pos (tail.fixed _ prev),J.symm]] at t
    exact ⟨_,t⟩

/-- This remains an explicit mathematical hypothesis on the covers of
long intervals. It is used only in the proof, never as input to engine. -/
def PatchedAccounts (I : Instance V) :=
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
      PatchedGrid J a x y R (targetSaving J a R x y xs) (requests x y qs)

theorem exclude (h : PatchedAccounts I) : ¬ Pending I := by
  rintro ⟨a,b,ne,o,nd,back,R,rad,light,_,x,y,xs,i,j,seg,sm,small,stuck,nest,inside,fail,_⟩
  obtain ⟨qs,_,sel,count,paid⟩ := h a b ne o nd back R rad light x y xs i j
    seg sm small stuck nest inside fail.1
  have pos := (Grid.Maximum.guessed I rad).2
  obtain ⟨w,m,cost,gain⟩ := grid_success chosen pos (nd.sublist seg.sublist) (muted_small sm _)
    (sub_limit rad.bound seg) sel count paid
  exact Rat.not_le.mpr (fail.2.2.2 w m cost) gain

theorem patched_records (h : PatchedAccounts I) : Program.Records I (engine I) (Grid.size I) :=
  (records_or_pending I).resolve_right (exclude h)

theorem patched_guarantee (h : PatchedAccounts I) (metric : ∀ x y, x ≠ y → 0 < I.d x y)
    (a b : V) (B : Rat) (hB : I.d a b ≤ B) :
    length I a b (search I a b B) ≤ B ∧
    optimum I a b B ≤ 2 * reward I a b (search I a b B) :=
  Program.main_of_records I _ _ metric (Nat.le_refl _) (patched_records h) a b B hB

theorem from_accounts (old : Accounts I) : PatchedAccounts I := by
  intro a b ne o nd back R rad light x y xs i j seg sm small stuck nest inside far
  obtain ⟨qs,m,sel,n,ok⟩ := old a b ne o nd back R rad light x y xs i j
    seg sm small stuck nest inside far
  exact ⟨qs,m,sel,n,original_grid ok⟩

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
