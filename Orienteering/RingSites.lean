import Orienteering.RingMenu

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}

namespace Reserve
variable {g t : Rat} {pack : List (Block V)} {u v : V} {base : V → Bool} {q : Trip V}

variable {k δ rad : Rat} {points : List V} {paths : List (Slice V)} {h : Slice V}
  {rings : List (Ring V)} {z : Ring V}


/-- The covering samples and the close attachment points are only
used to select a member of the menu in the proof. -/
structure Sites (I : Instance V) (A base : V → Bool) (g t k rad : Rat) (points : List V) : Prop where
  near : ∀ x y, base x → I.d x y ≤ g + 2*t → ∃ v ∈ points, I.d v y ≤ rad
  root : ∀ x, base x → ∃ v, A v ∧ I.d v x ≤ k

def site (I : Instance V) (points : List V) (rad : Rat) (x : V) :=
  (points.find? (fun v => decide (I.d v x ≤ rad))).getD x

def key (I : Instance V) (points : List V) (rad : Rat) (h : Slice V) :=
  (site I points rad h.trip.src,site I points rad h.trip.dst)

omit [DecidableEq V] in
theorem site_spec (ok : ∃ v ∈ points, I.d v x ≤ rad) :
    site I points rad x ∈ points ∧ I.d (site I points rad x) x ≤ rad := by
  unfold site
  cases h : points.find? (fun v => decide (I.d v x ≤ rad)) with
  | none =>
    obtain ⟨v,m,k⟩ := ok
    exact False.elim (List.find?_eq_none.mp h v m (decide_eq_true k))
  | some a => exact ⟨List.mem_of_find?_eq_some h,
      of_decide_eq_true (List.find?_some (p := fun v => decide (I.d v x ≤ rad)) h)⟩

def attach (I : Instance V) (A : V → Bool) (k : Rat) (x : V) :=
  (I.vertices.find? (fun v => A v && decide (I.d v x ≤ k))).getD x

omit [DecidableEq V] in
theorem Sites.attach_spec (s : Sites I A base g t k rad points) (m : base x) :
    A (attach I A k x) ∧ I.d (attach I A k x) x ≤ k := by
  unfold attach
  cases h : I.vertices.find? (fun v => A v && decide (I.d v x ≤ k)) with
  | none =>
    obtain ⟨v,p,l⟩ := s.root x m
    exact False.elim (List.find?_eq_none.mp h v (I.complete v)
      ((Bool.and_eq_true ..).mpr ⟨p,decide_eq_true l⟩))
  | some a =>
    have r := List.find?_some h
    simpa using r

theorem Sites.key_spec (s : Sites I A base g t k rad points) (c : Certified I A lam t g base h) :
    key I points rad h ∈ labels points ∧
    I.d (key I points rad h).1 h.trip.src ≤ rad ∧ I.d (key I points rad h).2 h.trip.dst ≤ rad := by
  have p := c.2.1
  have le := Rat.le_trans (endpoint I p.path) p.upper
  have left := site_spec (s.near _ h.trip.src p.start (by rw [I.diag]; exact Rat.le_trans (I.nonneg _ _) le))
  have right := site_spec (s.near _ _ p.start le)
  exact ⟨label_mem left.1 right.1,left.2,right.2⟩

def link (I : Instance V) (A : V → Bool) (k : Rat) (p : Slice V × Slice V) : Ring V :=
  ⟨attach I A k p.1.trip.src,p.1,p.2⟩

structure ValidRing (I : Instance V) (A : V → Bool) (lam t g k δ : Rat) (base : V → Bool)
    (z : Ring V) : Prop where
  fixed : A z.root
  left : Certified I A lam t g base z.left
  right : Certified I A lam t g base z.right
  short : Close I k δ z.root z.left.trip z.right.trip

omit [DecidableEq V] in
theorem across_site (l : I.d x u ≤ rad) (r : I.d y v ≤ rad) (eq : x = y) : I.d u v ≤ 2*rad := by
  subst y
  have a := I.triangle u x v
  rw [I.symm u x] at a; grind

theorem Sites.link_spec (s : Sites I A base g t k rad points) {p : Slice V × Slice V}
    (l : Certified I A lam t g base p.1) (r : Certified I A lam t g base p.2)
    (eq : key I points rad p.1 = key I points rad p.2) :
    ValidRing I A lam t g k (2*rad) base (link I A k p) := by
  obtain ⟨m,u⟩ := s.attach_spec l.2.1.start
  obtain ⟨_,a,b⟩ := s.key_spec l
  obtain ⟨_,c,d⟩ := s.key_spec r
  exact ⟨m,l,r,u,across_site a c (congrArg Prod.fst eq),across_site b d (congrArg Prod.snd eq)⟩


end Reserve

end Orienteering.Discount
