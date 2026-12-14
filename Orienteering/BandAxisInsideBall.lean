import Orienteering.BandAxisWindowPlan

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Blocks
open Carve
variable {E p T L W q h k k' : Nat} {s : Carve.Scales p T E}
  {c : Parameters} {R B₀ : Rat} {xs ys : List V} {F : Nat}

open Series.Landmarks (AllLight settingFor sampleQuota threshold)
variable {δ : Rat} {z₀ z₁ : Node V m} {fs : Pairs (Node V m)}


/- A window can start or end in the interior of a subdivided edge.
Enclose both ends by original vertices before using the sampling bound. -/
omit [DecidableEq V] in
theorem short_samples (light : AllLight I a R q h vs)
    (lim : Strip.Limited I a R vs) (pos : 0 ≤ R)
    (seg : List.IsInfix (x::xs) vs) (sm : Strip.Small I a R (x::xs))
    (nd : (x::xs).Nodup) (tr : Trail z₀ z₁ fs) (ne : fs ≠ [])
    (part : List.IsInfix (chain z₀ fs) (refined m (x::xs)))
    (width : (subdivide I m).d z₀ z₁ ≤ δ)
    (wide : 4*δ+50*R ≤ (settingFor q h R).width)
    (count : k+1 ≤ sampleQuota h) (bill : threshold q R ≤ (k:Rat)*g) :
    Sparse (subdivide I m) g k (chain z₀ fs) := by
  let J := subdivide I m
  have nn := Rat.le_trans (J.nonneg ..) width
  have f : steps_le I (12*R) (x::xs) :=
    strip_fine pos (limited_infix lim seg) sm Rat.le_refl
  obtain ⟨u,ys,mid,_,all,start,last⟩ :=
    enclose (by grind : 0 ≤ 12*R) f (part.subset (.head _)) nn
  have l := all z₀ (part.subset (.head _)) (by rw [J.diag]; exact nn)
  have r := all z₁ (part.subset (Band.last_mem tr)) width
  have core := in_core (refined_once m nd).1 (refined_infix m mid) part.sublist l
    ⟨_,r,last_of_chain tr⟩
  rcases last with rfl|⟨o,v,rfl,stop⟩
  · have size := core.length_le
    simp only [List.length_cons,List.length_map,refined,Refine.expand,
      List.length_nil] at size
    exact False.elim (ne (List.length_eq_zero_iff.mp (by omega)))
  have localPart : List.IsInfix (route u v o) vs := mid.trans seg
  have small : Strip.Small I a R (route u v o) := small_infix sm mid
  have cover (z : V) (mem : z ∈ route u v o) : I.d u z ≤ (settingFor q h R).width :=
    Rat.le_trans (hull_width pos nn (limited_infix lim localPart) start stop z mem) wide
  intro us sub size
  have d := sampled_cost light localPart small cover (sub.trans core) (Nat.le_trans size count)
  exact Rat.not_le.mp (fun k => Rat.not_le.mpr d (Rat.le_trans bill k))

end Blocks

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
