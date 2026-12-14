import Orienteering.BandConstrain

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}

def channel (I : Instance V) (p : V → Rat) (u v : V) (t : Rat) (A : V → Bool) :
    Zone V where
  allowed w := mask I p [u,v] t w &&
    decide (p u - 5*t ≤ p w ∧ p w ≤ p v + 5*t)
  vet w := !A w
  near _ _ := true

theorem in_channel (m : (channel I p u v t A).allowed z) :
    mask I p [u,v] t z ∧ p u - 5*t ≤ p z ∧ p z ≤ p v + 5*t := by
  simpa only [channel,Bool.and_eq_true,decide_eq_true_eq] using m

theorem channel_distance (nn : 0 ≤ t)
    (l : (channel I p u v t A).allowed y) (r : (channel I p u v t A).allowed z)
    (pu : mask I p [u,v] t u) (pv : mask I p [u,v] t v) (x : V) :
    (common I p x [u,v] t nn).d y z = I.d y z := by
  obtain ⟨fy,by',cy⟩ := in_channel l
  obtain ⟨fz,bz,cz⟩ := in_channel r
  have ok : legal (project I p x [u,v] t) [u,v] t (y,z) := by
    simp only [legal,List.all_cons,List.all_nil,Bool.and_eq_true,allowed,
      decide_eq_true_eq,project,fixed fy,fixed fz,fixed pu,fixed pv]
    exact ⟨.inr ⟨by',bz⟩,.inl ⟨cy,cz⟩,trivial⟩
  rw [common,unchanged _ nn ok]
  change I.d (retract x (mask I p [u,v] t) y) (retract x (mask I p [u,v] t) z) = _
  rw [fixed fy,fixed fz]

theorem channel_length (nn : 0 ≤ t) (pu : mask I p [u,v] t u) (pv : mask I p [u,v] t v)
    (ok : (channel I p u v t A).Legal es) (x : V) :
    total (metric (common I p x [u,v] t nn)) es = total (metric I) es := by
  apply congr_total
  rintro ⟨w,z⟩ m
  obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp (ok (w,z) m)
  exact channel_distance nn l r pu pv x

theorem channel_steps (h : ∀ z ∈ route u v xs, Z.allowed z) : Z.Legal (steps u v xs) := by
  induction xs generalizing u with
  | nil =>
    intro e m
    rw [steps] at m
    rw [List.mem_singleton.mp m]
    exact Bool.and_eq_true _ _ |>.mpr ⟨h u (.head _),h v (.tail _ (.head _))⟩
  | cons z xs ih =>
    have hw : ∀ w ∈ route z v xs, Z.allowed w := fun _ m => h _ (.tail _ m)
    rw [steps]
    exact List.forall_mem_cons.mpr ⟨Bool.and_eq_true _ _ |>.mpr ⟨h _ (.head _),hw _ (.head _)⟩,ih hw⟩

theorem channel_edges [DecidableEq V] (x y : V) (nu : u ≠ y) (nv : v ≠ x)
    (pu : mask I p [u,v] t u) (pv : mask I p [u,v] t v)
    (inside : (channel I p u v t A).Legal es) :
    ∀ g ∈ [(x,u),(v,y)], ∀ e ∈ es,
      ¬ Gap.usable (slot (project I p x [u,v] t) x y t g) e := by
  intro g mg e m
  obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp (inside e m)
  obtain ⟨fl,bl,cl⟩ := in_channel l
  obtain ⟨fr,br,cr⟩ := in_channel r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mg
  rcases mg with rfl|rfl
  · simp [Gap.usable,slot,nu,left,project,fixed pu,fixed fl,fixed fr]
    grind
  simp [Gap.usable,slot,nv,left,project,fixed pv,fixed fl,fixed fr,cl,cr]

end Orienteering.Discount.Carve.Band.Boundary
