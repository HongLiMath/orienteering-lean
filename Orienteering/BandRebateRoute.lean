import Orienteering.BandRebateTree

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
namespace Rebate
open Classical
noncomputable section
variable {D : Prune.Region V} {d : List V × V}

omit [DecidableEq V] in
theorem suffix (m : (F,G) ∈ loop H u vs) : ∃ C, F = H ++ C := by
  cases vs with
  | nil => contradiction
  | cons v vs =>
    rw [loop,List.mem_cons] at m
    rcases m with eq|later
    · exact ⟨[],by rw [List.append_nil]; exact (Prod.mk.inj eq).1⟩
    obtain ⟨C,inc⟩ := edit_prefix _ _ _ _ later
    exact ⟨_,inc.trans (List.append_assoc ..)⟩

/-- Both accounts below apply to the same emitted walk, even when
the right row changes the flow pairing and the forest. -/
theorem split_route (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route x y xs) qs) (count : qs.length ≤ extra/2+1) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y qs
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    ∀ l r, Consecutive (rates J B x m) l r →
    let H := rowArcs J x B M ds m l
    let fs := (Growth.run J B l).periods
    ∀ u, B u → ∀ vs, Covers J B H vs → Pivot.Links J B H vs φ c →
    ∀ p ∈ changes J x y B M ds m l r u, ∀ d ∈ views J x y B l p.1 p.2,
    ∃ C, p.1 = H ++ C ∧
    ∃ w ∈ trial sc I a R x y, value J d.1 ≤ reward I x y w ∧
      (∀ z ∈ d.1, M z → z ∈ route x y w) ∧
      ∀ z, B z →
        let base := 2*line J x y B M ds m l vs (lower J d)+2*c
        let g := signed H C vs z d.2
        length I x y w + total (metric I) H + prices fs (negative g) ≤
          base + total (gap J fs) C + prices fs (positive g) := by
  intro M J ds B m l r pair H fs u pin vs rep tree p mp d md
  obtain ⟨C,eq⟩ := suffix (H:=H) (F:=p.1) (G:=p.2)
    (vs:=order J x y B H (rowArcs J x B M ds m r) r) (u:=u) mp
  obtain ⟨w,mw,gain,vis,len⟩ :=
    Prefix.line_visits sc rp nd sm lim sel count l r pair u pin vs rep tree p mp d md
  refine ⟨C,eq,w,mw,gain,vis,?_⟩
  intro z fixed base g
  have e : charge J fs vs p.1-charge J fs vs H+2*prices fs (across z d.2) =
      localCost J fs H C vs z d.2 := by rw [eq,local_eq]
  have apply_sum {a b c e f h k i : Rat} (le : a ≤ b+c+e+f) (ok : e+f = h)
      (bal : h+k = i) : a+k ≤ b+c+i := by grind
  rw [Rat.add_assoc base]
  exact apply_sum (len z fixed) e (local_balance J fs H C vs z d.2)

end
end Rebate
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
