import Orienteering.BandWhole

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

def packet (I : Instance V) (x y : V) (M : V → Bool) (A : V → Bool)
    (H : List (V × V)) (lam : Rat) :=
  let J := focused I x M
  let w := ordinary J x x y [] 0 Rat.le_refl [] H A lam
  let ws := menu J (J.d x) x y [] 0 Rat.le_refl [] H A lam
  (w::ws).map (List.map (retract x M))

theorem packet_size (I : Instance V) (y : V) (M : V → Bool)
    (fixed : A x) (H : List (V × V)) (pos : 0 ≤ lam) :
    (packet I x y M A H lam).length ≤ perPrice I.vertices.length := by
  let J := focused I x M
  unfold packet
  rw [List.length_map,List.length_cons]
  exact Nat.succ_le_succ (menu_bound J (J.d x) x y [] Rat.le_refl [] H fixed pos)

omit [DecidableEq V] in
theorem empty_eq (J : Instance V) (x : V) : common J (J.d x) x [] 0 Rat.le_refl = J := rfl

theorem change (J : Instance V) (x y : V) (H : List (V × V)) :
    (plan J (J.d x) x y [] 0 [] H).change J (J.d x y - J.d x x) (feeL x 0) (feeR y 0) =
      total (metric J) H + (J.d x y - J.d x x) := by
  simp [Growth.Completion.Plan.change,plan,total,Rat.add_zero]

private theorem bill {d p s r f a e c k w : Rat}
    (len : 2*p+s ≤ 2*d) (pay : d-r ≤ f) (red : r ≤ 2*k)
    (short : w ≤ c) (b : c+a ≤ e+(d+a)-4*k) :
    w+p+s/2 ≤ e+2*f := by
  have := Rat.div_mul_cancel (a:=s) (b:=2) (by decide)
  grind

theorem rated (sel : Selection I a R (route x y xs) qs)
    (all : ∀ z ∈ route x y xs, M z) (lim : Strip.Limited I a R (route x y xs))
    (paired : Paired (requests x y qs) ts) (pos : 0 ≤ lam) (fee : Rat) :
    let J := focused I x M
    let ds := requests x y qs
    let A := mark x y x y ds
    let Z := zoneOf M A
    let g := Growth.run J A lam
    let H := arcs ts
    let gain := Transport.span I qs
    let ws := packet I x y M A H lam
    Z.Legal H → total (metric J) H - rebate (Zone.pool J Z g.periods ds) ts ≤ fee →
    Ordinary I a x y xs J A lam gain (2*fee) (value J (Growth.Completion.keep J H g.periods)) ws ∧
      Covered I a x y xs J A lam H gain (2*fee) ws := by
  intro J ds A Z g H gain ws ok pay
  have stop := all _ (Strip.endpoints (Strip.route_ends x y xs)).2
  have paths := anchored_flow J x y x y paired
  have fit := setup J paired
  have ct : Contacts J x R 0 [] (route x y xs) := by simp [Contacts]
  have len : 2*(I.d a y-I.d a x) + gain ≤ 2*total (metric J) H := by
    rw [paid_edges ok]
    exact paired.reversal I a R (fun e m => lim e (sel.mem e m) (sel.bad e m))
      sel.spaced sel.bad
  have red := credit (record J A pos).1 M ts
  have reEq := focused_reward I x y xs all
  have lenEq := focused_length I x x y xs all
  constructor
  · obtain ⟨re,rows,l,le⟩ := plain fit ct Rat.le_refl pos paths (includes sel)
    let w := ordinary J x x y [] 0 Rat.le_refl [] H A lam
    obtain ⟨short,more⟩ := back_to I x stop w
    refine ⟨rows,l,_,List.mem_map.mpr ⟨w,.head _,rfl⟩,Rat.le_trans re more,?_⟩
    change length J x y w + _ ≤ _ at le
    rw [empty_eq,change,lenEq,reEq] at le
    exact bill len pay red short le
  obtain ⟨_,rows,l,cover⟩ := interpolate_original fit ct Rat.le_refl pos paths (includes sel)
  refine ⟨rows,l,?_⟩
  intro rule m r lo hi
  obtain ⟨w,mem,re,le⟩ := cover rule m r lo hi
  obtain ⟨short,more⟩ := back_to I x stop w
  refine ⟨_,List.mem_map.mpr ⟨w,.tail _ mem,rfl⟩,Rat.le_trans re more,?_⟩
  rw [empty_eq,change,lenEq,reEq] at le
  exact bill len pay red short le

end Whole

end Orienteering.Discount.Carve.Band.Boundary
