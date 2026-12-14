import Orienteering.CarvePort
import Orienteering.CarveAnyWindow

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}

open Loops Growth.Cuts Refine Reserve
variable {t lam b : Rat} {S P : List V} {mask : V → Bool} {u v : V}

open Prune.Path Param Growth.Completion
variable {a₀ : V} {l r₁ η limit δ ε : Rat} {M p₀ : Nat}
  {links : List (V × V)} {gs : List (Group V)} {walks : Group V → List (V × V)}
  {js : List Job} {s₀ : Growth.State V}

open Growth.Completion.Restricted.Series.Landmarks

namespace Scales
variable {E q d extra : Nat} {R : Rat} (s : Scales (extra+3) (variationFactor q) E)
    {vs : List V} {finish : V} {i j : Strip.State V} {other : List V}


omit [DecidableEq V] in
theorem unmute_small (p : V → Bool) (sm : Strip.Small (muted I p) a₀ R vs) :
    Strip.Small I a₀ R vs := by
  induction vs with
  | nil => trivial
  | cons z vs ih =>
    cases vs with
    | nil => trivial
    | cons k ks => exact ⟨sm.1,ih sm.2⟩

omit [DecidableEq V] in
theorem mask_light (p : V → Bool) (pos : 0 < R) (lim : Strip.Limited I a₀ R vs)
    (light : AllLight I a₀ R q d vs) : AllLight (muted I p) a₀ R q d vs := by
  rcases segment_choice (I:=muted I p) q d pos lim with ok | ⟨u,v,xs,long,sm,sub⟩
  · exact ok
  exact False.elim (light.small ⟨u,v,xs,⟨long.central,long.sample⟩,unmute_small _ sm,sub⟩)

theorem selected (ep : 16777216 ≤ E) (pos : 0 < R)
    (nd : vs.Nodup) (lim : Strip.Limited I a₀ R vs) (light : AllLight I a₀ R q s.fineDepth vs)
    (left : Strip.loc a₀ finish i = x)
    (sub : List.IsInfix (route x y xs) vs) (sm : Strip.Small I a₀ R (route x y xs))
    (inside : Strip.Inside I a₀ i j (route x y xs))
    (center : ∀ z ∈ route x y xs, I.d x z ≤ (settingFor q s.fineDepth R).width)
    (sel : Band.Selection I a₀ R (route x y xs) qs) (size : 2*qs.length+1 ≤ extra+3)
    (want : δ ≤ Transport.span I qs/2 - 33*tolerance E R) :
    let B := (s.book I a₀ finish R).states I a₀ finish
    let port := portId I (s.draft I a₀ finish R)
    ∃ w ∈ s.offered I a₀ finish R i j y,
      reward I x y xs ≤ value I (fresh B (port i) (port j) (route x y w)) ∧
      length I x y w + (I.d a₀ y - I.d a₀ x) + δ ≤ 2*length I x y xs := by
  let mask := regionMask I a₀ i j
  let J := muted I mask
  obtain ⟨w,mem,re,le⟩ := s.many_window (I:=J) (qs:=qs) (δ:=δ) (by omega) pos nd
    lim (mask_light mask pos lim light) sub (muted_small sm mask) center ⟨sel.mem,sel.bad,sel.spaced⟩ size want
  have onPath : ∀ z ∈ route x y xs, mask z = true := fun z m => decide_eq_true (inside z m)
  dsimp only
  refine ⟨w,?_,?_,?_⟩
  · rw [offered,left]
    exact mem
  · rw [← muted_reward I x y xs onPath]
    refine Rat.le_trans re (masked_credit _ ?_)
    intro z m
    unfold book
    rw [port_past,port_past]
    exact of_decide_eq_true m
  unfold J at le
  rw [muted_length,muted_length] at le
  change length I x y w ≤ 2*length I x y xs - (I.d a₀ y - I.d a₀ x) - δ at le
  grind

end Scales

end Orienteering.Discount.Carve
