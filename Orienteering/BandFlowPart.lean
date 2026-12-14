import Orienteering.BandComponents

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

open Transport

/-- Join the two endpoints of each reversal for this test only.
No arc is added to the walk or to the flow. -/
def mainSide (J : Instance V) (x y : V) (qs H : List (V × V)) (v : V) :=
  let f := (seed J ((x,y)::(qs ++ H))).name
  decide (f v = f x)

def central (J : Instance V) (x y : V) (qs H : List (V × V)) :=
  qs.filter (fun e => mainSide J x y qs H e.1)

theorem same_side (J : Instance V) (m : (u,v) ∈ (x,y)::(qs++es)) :
    mainSide J x y qs es u = mainSide J x y qs es v := by
  have eq : (seed J ((x,y)::(qs ++ es))).name u =
      (seed J ((x,y)::(qs ++ es))).name v := Wood.scan_covers J (Wood.empty V) m
  simp only [mainSide,eq]

theorem ends_main (J : Instance V) (x y : V) (qs H : List (V × V)) :
    mainSide J x y qs H x ∧ mainSide J x y qs H y := by
  have first : mainSide J x y qs H x := by simp [mainSide]
  exact ⟨first,(same_side J (.head _)).symm ▸ first⟩

omit [DecidableEq V] in
theorem local_dual (I : Instance V) (es : List (V × V)) (f : V → Rat)
    (lip : ∀ e ∈ es, f e.2 - f e.1 ≤ I.d e.1 e.2) :
    Transport.net (asFlow es) f ≤ total (metric I) es := by
  induction es with
  | nil => exact Rat.le_refl
  | cons e es ih =>
    obtain ⟨one,tail⟩ := List.forall_mem_cons.mp lip
    specialize ih tail
    change 1*(f e.2 - f e.1) + Transport.net (asFlow es) f ≤ I.d e.1 e.2 + total (metric I) es
    grind

/-- Separate potentials can be used on the two sides. Only the
one containing the endpoints pays a loss in the projection. -/
theorem split_reversal (I J : Instance V) (pair : Paired (requests x y qs) ts)
    (size : ∀ e ∈ qs, I.d e.1 e.2 ≤ R) (sep : Separated I a R qs) :
    let H := arcs ts
    I.d a y - I.d a x + 2*span I qs - dropSum I a (central J x y qs H) ≤
      total (metric I) H := by
  intro H
  let side := mainSide J x y qs H
  let small := central J x y qs H
  have sub : small.Sublist qs := List.filter_sublist
  obtain ⟨f,h⟩ := Transport.potential I a R small (fun e m => size e (sub.subset m))
    (List.Pairwise.sublist sub sep)
  obtain ⟨k,l⟩ := Transport.potential I a R qs size sep
  let p := fun v => if side v then f v else k v
  have tight : ∀ e ∈ qs, p e.1 - p e.2 = I.d e.1 e.2 := by
    intro e mem
    have eq : side e.1 = side e.2 := same_side J (.tail _ (List.mem_append.mpr (.inl mem)))
    simp only [p,← eq]
    split
    · next yes => exact h.tight e (List.mem_filter.mpr ⟨mem,yes⟩)
    exact l.tight e mem
  have lip : ∀ e ∈ H, p e.2 - p e.1 ≤ I.d e.1 e.2 := by
    intro e mem
    have eq : side e.1 = side e.2 := same_side J (.tail _ (List.mem_append.mpr (.inr mem)))
    simp only [p,eq]
    split
    · exact h.lip _ _
    exact l.lip _ _
  have bal : Transport.Balance x y qs (asFlow H) := by
    intro v
    unfold H
    rw [as_net,pair.net,request_net]
  have le := local_dual I H p lip
  rw [Transport.Balance.test I bal p,Transport.demand,tight_sum I p tight] at le
  have s := ends_main J x y qs H
  simp only [p,side,s.1,s.2,if_true] at le
  have lo := h.lower y
  have up := h.upper x
  change I.d a y - I.d a x + 2*span I qs - dropSum I a small ≤ _
  grind

end Whole

end Orienteering.Discount.Carve.Band.Boundary
