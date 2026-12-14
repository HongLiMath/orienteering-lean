import Orienteering.CarveSeparation

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}


open Loops Growth.Cuts Refine Reserve
variable {t lam b : Rat} {S P : List V} {mask : V → Bool} {u v : V}


/- Keep the projection vertex even if it lies outside the fine net.
Adding the same nonnegative length to all its incident edges does not
change differences of projections on retained vertices. -/
structure Pad (V : Type) where
  root : V
  amount : Rat
  nn : 0 ≤ amount

namespace Pad
variable (p : Pad V)

def extra (v : V) : Rat := if v = p.root then p.amount else 0

def cost (I : Instance V) (u v : V) :=
  if u = v then 0 else I.d u v + p.extra u + p.extra v

theorem extra_nn (v : V) : 0 ≤ p.extra v := by
  unfold extra
  split
  · exact p.nn
  exact Rat.le_refl

theorem more (I : Instance V) (u v : V) : I.d u v ≤ p.cost I u v := by
  have := p.extra_nn u
  have := p.extra_nn v
  rw [cost]
  split
  · next eq => rw [eq,I.diag]; exact Rat.le_refl
  grind

def metric (I : Instance V) : Instance V where
  vertices := I.vertices
  complete := I.complete
  once := I.once
  d := p.cost I
  w := I.w
  positive := I.positive
  nonneg u v := Rat.le_trans (I.nonneg _ _) (p.more I u v)
  diag u := by simp [cost]
  symm u v := by
    unfold cost
    rw [I.symm u v]
    grind
  triangle u v w := by
    by_cases eq : u = w
    · rw [eq,cost,if_pos rfl]
      have h := Rat.le_trans (I.nonneg w v) (p.more I w v)
      have k := Rat.le_trans (I.nonneg v w) (p.more I v w)
      grind
    by_cases l : u = v
    · subst v; rw [show p.cost I u u = 0 by simp [cost],Rat.zero_add]; exact Rat.le_refl
    by_cases r : v = w
    · subst w; rw [show p.cost I v v = 0 by simp [cost],Rat.add_zero]; exact Rat.le_refl
    rw [cost,if_neg eq,cost,if_neg l,cost,if_neg r]
    have := p.extra_nn v
    have := I.triangle u v w
    grind

theorem same (I : Instance V) (l : u ≠ p.root) (r : v ≠ p.root) :
    (p.metric I).d u v = I.d u v := by
  change p.cost I u v = _
  rw [cost]
  split
  · next eq => rw [eq,I.diag]
  simp [extra,l,r,Rat.add_zero]

theorem projection (I : Instance V) (m : v ≠ p.root) :
    (p.metric I).d p.root v = I.d p.root v + p.amount := by
  change p.cost I p.root v = _
  simp [cost,extra,m,Ne.symm m,Rat.add_zero]

theorem away (I : Instance V) (m : v ≠ p.root) : p.amount ≤ (p.metric I).d p.root v := by
  rw [p.projection I m]
  have := I.nonneg p.root v
  grind

end Pad

end Orienteering.Discount.Carve
