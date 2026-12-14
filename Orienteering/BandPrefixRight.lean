import Orienteering.BandPrefixCover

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

/-- All old virtual edge endpoints and the entire right ordinary
walk can be retained together, without changing the left multiplier. -/
def unionList (H : Pairs V) (vs : List V) := vs ++ H.flatMap (fun e => [e.1,e.2])

omit [DecidableEq V] in
theorem union_mem (H : Pairs V) (vs : List V) (z : V) :
    z ∈ unionList H vs ↔ z ∈ vs ∨ onPath H z := by
  simp [unionList,onPath]

theorem entire_right (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs)) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y []
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    let f := level J B x (zoneOf M B) ds (m+1)
    ∀ l r, Consecutive (rates J B x m) l r →
    let H := rowArcs J x B M ds m l
    let G := rowArcs J x B M ds m r
    f l < f r →
    let right := route x y (rightWalk J x y B G r)
    let front := order J x y B H G r
    ∀ u, u = x ∨ u = y →
    ∃ w ∈ trial sc I a R x y, f r ≤ reward I x y w ∧
      (∀ z, z ∈ right ∨ onPath H z → M z → z ∈ route x y w) ∧
      length I x y w ≤ I.d x y+2*(beta R/8)+prefixFee I J x y u l front := by
  intro M J ds B m f l r pair H G rise right front u base
  have sel : Selection I a R (route x y xs) [] := ⟨by simp,by simp,.nil⟩
  have fixed : B x := mark_start ..
  have last : B y := by simp [B,mark]
  have pin : B u := base.elim (fun e => e.symm ▸ fixed) (fun e => e.symm ▸ last)
  have lp := nonneg_rates J B x (ends pair).1
  have up := nonneg_rates J B x (ends pair).2
  have legal : (zoneOf M B).Legal (steps x y xs) := channel_steps (on_disk nd (Rat.le_of_lt rp) sm lim)
  have paid := (constrained (sel.simultaneous rp lim)
    (Scales.steps_le J nd) legal fixed up (cap_bound J x) (Nat.succ_pos m)).1
  let zs := unionList H right
  have high : f r ≤ value J zs :=
    Rat.le_trans (right_prize sel paid up J)
      (value_mono J (fun z hz => (union_mem H right z).mpr (.inl hz)))
  have cover : ∀ z ∈ zs, (B z = true ∨ onPath H z) ∨ z ∈ front := by
    intro z m
    rcases (union_mem H right z).mp m with m|m
    · exact right_cover fixed last J H G r z m
    exact .inl (.inr m)
  have gap : ¬ zs ⊆ Growth.Completion.keep J H (Growth.run J B l).periods :=
    fun sub => Rat.not_le.mpr rise (Rat.le_trans high (value_mono J (fun _ h => sub h)))
  obtain ⟨p,mp,d,md,_,hit,_,_,w,mw,gain,vis,cost⟩ :=
    joint_walk sc rp nd sm lim l r pair u pin front [] (List.append_nil _).symm zs cover gap
  have add {a b c d : Rat} (h : a ≤ b+c) (k : c ≤ d) : a ≤ b+d := by grind
  exact ⟨w,mw,Rat.le_trans high gain,fun z m => vis z ((union_mem H right z).mpr m),
    add cost (fee_le I J lp base hit)⟩

end Prefix
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
