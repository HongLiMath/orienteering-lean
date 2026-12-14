import Orienteering.BandPort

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
    {vs o : List V} {finish : V}

variable {i j : Strip.State V} {other : List V}

theorem windowFund (pos : 0 < R) (nd : vs.Nodup) (lim : Strip.Limited I a₀ R vs)
    (left : Strip.loc a₀ finish i = x) (free : Grid.fee I a₀ R y (Strip.loc a₀ finish j) = 0)
    (sub : List.IsInfix (route x y xs) vs) (sm : Strip.Small I a₀ R (route x y xs))
    (nested : Strip.past I a₀ i ⊆ Strip.past I a₀ j)
    (inside : Strip.Inside I a₀ i j (route x y xs))
    (ok : Band.Success s (muted I (regionMask I a₀ i j)) a₀ R x y xs) :
    FundedStrip I a₀ finish (s.windowDraft I a₀ finish R) R (charge I R) i j (route x y xs) := by
  obtain ⟨w,m₀,⟨price,strong⟩,rwrd⟩ := ok
  let mask := regionMask I a₀ i j
  have m : w ∈ s.windowOffered I a₀ finish R i j y := by
    rw [windowOffered,left]; exact m₀
  have onPath : ∀ z ∈ route x y xs, mask z = true := fun z h => decide_eq_true (inside z h)
  have re : reward I x y xs ≤ value I (fresh ((s.windowBook I a₀ finish R).states I a₀ finish)
      (portId I (s.windowDraft I a₀ finish R) i) (portId I (s.windowDraft I a₀ finish R) j)
        (route x y w)) := by
    rw [← muted_reward I x y xs onPath]
    refine Rat.le_trans rwrd (masked_credit _ ?_)
    intro z h
    unfold windowBook
    rw [port_past,port_past]
    exact of_decide_eq_true h
  have bill : ∃ δ, 0 ≤ δ ∧ (Strip.Hit I a₀ R (route x y xs) → required I R ≤ δ) ∧
      length I x y w + (I.d a₀ y - I.d a₀ x) + δ ≤ 2*length I x y xs := by
    by_cases big : Strip.Hit I a₀ R (route x y xs)
    · specialize strong big
      rw [muted_length,muted_length] at strong
      exact ⟨R/3,Rat.le_trans (charge_estimate I pos).2.1 (charge_estimate I pos).2.2,
        fun _ => (charge_estimate I pos).2.2,strong⟩
    rw [muted_length,muted_length] at price
    exact ⟨0,Rat.le_refl,fun h => False.elim (big h),by rw [Rat.add_zero]; exact price⟩
  obtain ⟨δ,nn,hit,le⟩ := bill
  let args := s.windowDraft I a₀ finish R
  let B := args.makeBook I a₀ finish
  have node : B.node I a₀ finish (portId I args i) = x := (port_node ..).trans left
  have mem := s.windowAdd_mem m
  have comp := direct_component (book:=B) (i₀:=portId I args i) (i₁:=portId I args j)
    x y xs w (charge I R) mem (portId_valid ..) node
    (by unfold B; rw [port_past,port_past]; exact nested) re le
  have part : WithinStrip I a₀ R x y xs := by
    refine ⟨nd.sublist sub.sublist,?_,sm⟩
    obtain ⟨pre,post,e⟩ := sub
    rw [← e] at lim
    exact Strip.limit_right (Strip.limit_left lim)
  have short := part.zero (Rat.le_of_lt pos)
  have edge : Grid.fee I a₀ R y (B.node I a₀ finish (portId I args j)) = 0 := by
    unfold B
    rw [port_node]; exact free
  have extra := Rat.mul_nonneg (Rat.natCast_nonneg (a:=(route x y xs).length))
    (Grid.unit_pos I (Rat.le_of_lt pos))
  have portion : Portion I a₀ finish B R (charge I R) (portId I args i) (portId I args j)
      (route x y xs) δ 1 := by
    rw [← node] at comp short ⊢
    exact short_portion comp short edge
  refine ⟨δ,1,portion,by simp [route]; omega, Rat.add_nonneg nn extra,?_⟩
  intro has
  exact Rat.le_trans (hit has) (by grind)

end Scales

end Orienteering.Discount.Carve
