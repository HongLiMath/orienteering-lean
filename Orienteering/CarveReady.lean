import Orienteering.CarveLayout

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


/-- Geometric and flow information shared by all multiplier ranges.
The samples in S are permanent but do not all enter the anchor list Z. -/
structure WindowData (f : Region V) (x y : V) (xs : List V) (qs : List (V × V))
    (g α κ b : Rat) (n M : Nat) (Z P : List V) (A : V → Bool) (gs : List (Group V))
    (links : List (V × V)) (walks : Group V → List (V × V)) : Prop where
  first : f.start = x
  fixed : A x
  last : A y
  incl : ∀ z, A z → z ∈ route x y xs
  anchor : ∀ z ∈ Z, A z
  pins : ∀ z ∈ f.S, A z
  roots : P ⊆ Z
  nets : Nets f.I f.t b (route x y xs) f.S P
  room : 4*g < f.gap ∧ g+2*f.t < f.gap ∧ b+f.t+κ < f.gap
  service : Service f.J g α κ n M x y qs (steps x y xs) Z A gs links walks
  demand : Demand f.J A Z f.origin x y gs links qs

namespace WindowData
variable {f : Region V} (w : WindowData f x y xs qs g α κ b n M Z P A gs links walks)
include w

theorem start : f.start ∈ route x y xs := by rw [w.first]; exact .head _

theorem marked : Reserve.Marked gs walks f.base :=
  f.marked w.nets w.start w.service (by rw [chain_steps]; exact List.Subset.refl _) w.room.1

theorem allowed (e : V × V) (m : (oneLayout x y gs links qs).possible e) :
    f.base e.1 ∧ f.base e.2 := by
  rcases m with link|⟨j,mj,edge⟩
  · rw [links_eq] at link
    have a := w.service.ends e link
    exact ⟨f.safe (f.covers w.nets (w.incl _ a.1)),
      f.safe (f.covers w.nets (w.incl _ a.2.2.1))⟩
  rw [groups_eq] at mj
  have good := f.zones w.nets w.start w.service
    (by rw [chain_steps]; exact List.Subset.refl _) w.room.1 j mj
  obtain ⟨l,r⟩ := (Bool.and_eq_true _ _).mp edge
  exact ⟨good _ l,good _ r⟩

theorem joined (pn : 0 ≤ lam) (e : V × V) (m : (oneLayout x y gs links qs).possible e) :
    (sample f.J A lam f.t).rep e.1 = (sample f.J A lam f.t).rep e.2 :=
  f.merged w.nets w.start w.pins pn (w.allowed e m).1 (w.allowed e m).2

theorem ends (pn : 0 ≤ lam) :
    (sample f.J A lam f.t).rep x = (sample f.J A lam f.t).rep y :=
  f.merged w.nets w.start w.pins pn (f.safe (f.covers w.nets (w.incl _ w.fixed)))
    (f.safe (f.covers w.nets (w.incl _ w.last)))

theorem data (grid : Mix.Grid f.J A x l r₁ η limit m js) (pos : 0 ≤ κ) (pp : 0 < p₀) :
    Data f.J A (onePlan f.origin x y) l r₁ η limit f.t κ α m n p₀ js Z (oneLayout x y gs links qs)
      0 zeroSide zeroSide walks :=
  one_data grid w.nets.clock pos pp w.service w.demand (w.joined grid.sides.1)

theorem area (pn : 0 ≤ l) :
    Admissible (onePlan f.origin x y) (sample f.J A l f.t) (fun v => f.base v) :=
  ⟨fun _ _ hu hv => f.merged w.nets w.start w.pins pn hu hv,by simp [onePlan]⟩

end WindowData

end Orienteering.Discount.Carve
