import Orienteering.CarvePad

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}


open Loops Growth.Cuts Refine Reserve
variable {t lam b : Rat} {S P : List V} {mask : V → Bool} {u v : V}


/-- Keep the origin for measuring the projection, also when it is
outside the sampled subpath. Only vertices covered by the net pay out. -/
structure Region (V : Type) where
  I : Instance V
  origin : V
  start : V
  S : List V
  t : Rat
  gap : Rat
  pos : 0 ≤ gap

namespace Region
variable (f : Region V)

def covered (v : V) := keep f.I f.S f.t v
def allowed (v : V) := f.covered v || decide (v = f.origin)
def base (v : V) := f.covered f.origin || decide (v ≠ f.origin)
def image := retract f.start f.allowed

def post : Pad V :=
  ⟨f.origin,if f.covered f.origin then 0 else f.gap,by split; exact Rat.le_refl; exact f.pos⟩

def J := Growth.Cuts.muted (focused (f.post.metric f.I) f.start f.allowed) f.covered

theorem cost (u v : V) :
    f.J.d u v = (f.post.metric f.I).d (f.image u) (f.image v) := rfl

theorem longer (u v : V) : f.I.d (f.image u) (f.image v) ≤ f.J.d u v :=
  f.post.more f.I _ _

theorem here {v : V} (m : f.covered v) : f.image v = v := by
  simp [image,retract,allowed,m]

theorem origin_fixed : f.image f.origin = f.origin := by simp [image,retract,allowed]

theorem safe {v : V} (m : f.covered v) : f.base v := by
  by_cases eq : v = f.origin
  · subst v; simp [base,m]
  simp [base,eq]

theorem value {v : V} (m : f.covered v) : f.J.w v = f.I.w v := by
  simp [J,muted,focused,allowed,m,Pad.metric]

theorem charged (v : V) (paid : 0 < f.J.w v) :
    f.covered v ∧ f.image v = v ∧ f.J.w v = f.I.w v := by
  have m : f.covered v := by
    by_cases m : f.covered v
    · exact m
    change 0 < (if f.covered v then _ else 0) at paid
    rw [if_neg m] at paid
    exact False.elim (Rat.not_le.mpr paid Rat.le_refl)
  exact ⟨m,f.here m,f.value m⟩

theorem free {v : V} (h : f.covered v) : f.post.extra v = 0 := by
  by_cases eq : v = f.origin
  · subst v; simp [Pad.extra,post,h]
  simp [Pad.extra,post,eq]

theorem same {u v : V} (l : f.covered u) (r : f.covered v) :
    f.J.d u v = f.I.d u v := by
  rw [f.cost,f.here l,f.here r]
  change f.post.cost f.I u v = _
  rw [Pad.cost,f.free l,f.free r]
  split
  · next eq => rw [eq,f.I.diag]
  rw [Rat.add_zero,Rat.add_zero]

theorem shifted {v : V} (m : f.covered v) :
    f.J.d f.origin v = f.I.d f.origin v + f.post.amount := by
  by_cases eq : v = f.origin
  · subst v
    rw [f.J.diag,f.I.diag]
    simp [post,m,Rat.zero_add]
  rw [f.cost,f.origin_fixed,f.here m]
  exact f.post.projection f.I eq

end Region

end Orienteering.Discount.Carve
