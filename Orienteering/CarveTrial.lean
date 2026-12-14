import Orienteering.CarveParameters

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


/-- A trial is specified entirely by vertices and pairs of vertices.
No internal comparison path is part of its data. -/
structure Trial (V : Type) where
  x : V
  y : V
  S : List V
  P : List V
  w : Carve.Plan V

namespace Trial
variable {E q d slots : Nat} {R : Rat} (e : Trial V) (s : Scales slots (variationFactor q) E)

def anchors := anchorsOf e.x e.y e.w e.P
def fixed := active e.anchors e.S
def region (I : Instance V) (a : V) (d : Nat) (R : Rat) :=
  s.localMetric I a e.x e.S d R
def groups (I : Instance V) (a : V) (d : Nat) (R : Rat) :=
  e.w.groups (e.region s I a d R).J (s.mesh R) s.D s.H e.anchors
def layout (I : Instance V) (a : V) (d : Nat) (R : Rat) :=
  oneLayout e.x e.y (e.groups s I a d R) e.w.links [(e.x,e.y)]

structure Works (I : Instance V) (a : V) (d : Nat) (R : Rat) (xs : List V) (n : Nat)
    (e : Trial V) (s : Scales 3 (variationFactor q) E) : Prop where
  dist : (e.region s I a d R).J.d e.x e.y = R
  cheap : total (metric (e.region s I a d R).J) e.w.links ≤ Scales.tolerance E R
  save : 2*(I.d a e.y - I.d a e.x) < R
  aligned : (e.region s I a d R).J.d a e.y - (e.region s I a d R).J.d a e.x =
    I.d a e.y - I.d a e.x
  valid : ∃ walks, WindowData (e.region s I a d R) e.x e.y xs [(e.x,e.y)] (s.mesh R)
    (Scales.tolerance E R) (s.limit R) (s.spacing₂ R) n s.maximum e.anchors e.P e.fixed
      (e.groups s I a d R) e.w.links walks

end Trial

open Growth.Completion.Restricted.Series.Landmarks

namespace Scales
variable {E q d : Nat} {R : Rat} (s : Scales 3 (variationFactor q) E)
    {vs : List V}

theorem prepare_trial (deep : 32*s.depth ≤ d) (pos : 0 < R)
    (net : Nets I (spacing q d R) (s.spacing₂ R) (route x y xs) S P)
    (bad : Grid.bad I a₀ (x,y)) (eq : I.d x y = R) {w : Carve.Plan V}
    (ok : Valid (s.localMetric I a₀ x S d R).J (s.mesh R) (tolerance E R)
      (s.limit R) s.D s.H n s.maximum x y [(x,y)] (steps x y xs) w)
    (cheap : total (metric (s.localMetric I a₀ x S d R).J) w.links ≤ tolerance E R) :
    Trial.Works I a₀ d R xs n ⟨x,y,S,P,w⟩ s := by
  let f := s.localMetric I a₀ x S d R
  have h : Nets f.I f.t (s.spacing₂ R) (route x y xs) f.S P := net
  obtain ⟨l,r⟩ := Strip.endpoints (Strip.route_ends x y xs)
  refine ⟨(f.agrees h x l y r).trans eq,cheap,?_,?_,f.setup h rfl bad (s.protection deep pos I a₀ x S) ok⟩
  · change 2*(I.d a₀ y-I.d a₀ x) < R
    rw [← eq]; exact bad
  change f.J.d f.origin y - f.J.d f.origin x = f.I.d f.origin y - f.I.d f.origin x
  rw [f.shifted (f.covers h r),f.shifted (f.covers h l)]
  grind

end Scales

end Orienteering.Discount.Carve
