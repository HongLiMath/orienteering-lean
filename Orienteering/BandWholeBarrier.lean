import Orienteering.BandWholeRight
import Orienteering.BandBarrier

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

variable {q E extra : Nat} {sc : Scales (extra+3) (variationFactor q) E}

theorem shortfall (fail : Deficit sc I a R x y xs) (pos : 0 < R) :
    let m := ticks I.vertices.length
    Shortfall I a R x y xs (table I x y (disk I x (beta R)) (m+1) m (extra/2+1)) := by
  intro m w mw re
  have mem : tidy x y w ∈ trial sc I a R x y := List.mem_append.mpr (.inr
    (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,mw,rfl⟩))))))
  apply Rat.not_le.mp
  intro le
  apply Rat.not_le.mpr (fail.2.2.2 _ mem ?_) (Rat.le_trans re (tidy_reward I x y w))
  have shorter := shortcut_length I x y (tidy_sublist x y w)
  have third : R/3*3 = R := Rat.div_mul_cancel (by decide)
  clear fail
  unfold targetSaving at le
  split at le
  · exact ⟨by grind,fun _ => by grind⟩
  next no =>
    exact ⟨by grind,fun hit => False.elim (no hit)⟩

omit [DecidableEq V] in
theorem margin {g : Rat} (pos : 0 < R) (small : Scales.outside R < g)
    (big : Strip.Hit I a R (route x y xs) → R ≤ g) :
    targetSaving I a R x y xs + 6*(beta R/8) + g/8 ≤ g/2 := by
  have := beta_eq R
  have := scale_eq R
  have := Rat.div_mul_cancel (a:=g) (b:=8) (by decide)
  have := Rat.div_mul_cancel (a:=g) (b:=2) (by decide)
  have := Rat.div_mul_cancel (a:=beta R) (b:=8) (by decide)
  have := Rat.div_mul_cancel (a:=R) (b:=3) (by decide)
  unfold targetSaving
  split <;> grind

private theorem zero {g s c d t e z : Rat}
    (h : s+6*(t/8)+g/8 ≤ g/2) (nn : 0 ≤ t/8) (ub : z ≤ t/8)
    (b : g/2 < s+4*0*e-2*d+2*(c+z)) : g/8 < 2*c-2*d := by grind

private theorem lower {g s c d t z : Rat}
    (h : s+6*(t/8)+g/8 ≤ g/2) (nn : 0 ≤ t/8) (ub : z ≤ t/8)
    (b : g/2 < s+d+2*(c+z)) : g/8 < d+2*c := by grind

private theorem upper {b w d s l r k g t c : Rat}
    (h : s+6*(t/8)+g/8 ≤ g/2)
    (fail : 2*b < w+d+s) (le : w+d+g/2 ≤ 2*b+4*l*r-2*k+(2*c+6*(t/8))) :
    g/8 < 4*l*r+(2*c-2*k) := by grind

theorem barrier (fail : Deficit sc I a R x y xs) (rp : 0 < R)
    (nd : (route x y xs).Nodup) (sm : Strip.Small I a R (route x y xs))
    (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route x y xs) qs) (count : qs.length ≤ extra/2+1)
    (small : Scales.outside R < Transport.span I qs)
    (big : Strip.Hit I a R (route x y xs) → R ≤ Transport.span I qs) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y qs
    let B := mark x y x y ds
    let Z := zoneOf M B
    Barrier I x y xs J B Z ds x y xs (Transport.span I qs) (ticks I.vertices.length) := by
  intro M J ds B Z
  let m := ticks I.vertices.length
  have nn := (beta_small rp).1
  have nn8 : 0 ≤ beta R/8 := by
    have := Rat.div_mul_cancel (a:=beta R) (b:=8) (by decide)
    grind
  have goal := margin rp small big
  have all := on_disk nd (Rat.le_of_lt rp) sm lim
  have bad := shortfall fail rp
  have full := enumerated rp nd all lim sel count (Nat.succ_pos m) m
  have q : value J (route x y xs) = reward I x y xs := focused_reward I x y xs all
  have rise := bracket J (mark_start x y x y ds) Z ds (m+1) m (route x y xs)
  dsimp only at rise
  rw [q] at rise
  rcases rise with high|⟨l,r,pair,nnl,lr,low,high⟩
  · obtain ⟨rows,lg,le⟩ := bad.price high (full 0 (.head _)).1
    have err := error I nn (mark_start x y x y ds) (Rat.le_refl (a:=(0:Rat))) Z ds
    exact .inl ⟨high,rows,lg,zero goal nn8 err le⟩
  have jump := bad.jump low (full _ (Param.endpoints pair).1).2
  obtain ⟨rows,lg,w,mem,re,le⟩ := right rp nd sm lim sel count l r pair
  have too := bad w mem (Rat.le_trans high re)
  refine .inr ⟨l,r,pair,nnl,lr,low,high,?_,rows,lg,upper goal too le⟩
  rcases jump with miss|⟨other,ledger,b⟩
  · exact .inl miss
  have err := error I nn (mark_start x y x y ds) nnl Z ds
  exact .inr ⟨other,ledger,lower goal nn8 err b⟩

end Whole

end Orienteering.Discount.Carve.Band.Boundary
