import Orienteering.CarveHit

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}


open Prune.Path Refine Growth.Cuts Growth.Completion.Restricted.Series.Landmarks

variable {J : Instance V} {ys : List V}

/-- Restrict the metric away from the comparison segment without changing
the edge lengths used by its decomposition. -/
def Agrees (I J : Instance V) (xs : List V) :=
  ∀ x ∈ xs, ∀ y ∈ xs, J.d x y = I.d x y

theorem Agrees.sub (eq : Agrees I J xs) (m : ys ⊆ xs) : Agrees I J ys :=
  fun u mu v mv => eq u (m mu) v (m mv)

theorem Agrees.along (eq : Agrees I J xs) : Strip.along J.d xs = Strip.along I.d xs := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    cases xs with
    | nil => rfl
    | cons v xs =>
      rw [Strip.along,Strip.along,eq u (.head _) v (.tail _ (.head _))]
      rw [ih (eq.sub (fun _ h => .tail _ h))]

theorem Agrees.sparse (eq : Agrees I J xs) (sp : Sparse I g K xs) : Sparse J g K xs := by
  intro ys h l
  rw [(eq.sub h.subset).along]
  exact sp ys h l

theorem member_arc (p : Trail x y es) {e : V × V} (m : e ∈ es) :
    e.1 ∈ chain x es ∧ e.2 ∈ chain x es := by
  induction p with
  | nil => cases m
  | cons _ ih =>
    rcases List.mem_cons.mp m with rfl | h
    · exact ⟨.head _,.tail _ (.head _)⟩
    obtain ⟨l,r⟩ := ih h
    exact ⟨.tail _ l,.tail _ r⟩

theorem Agrees.tiny (eq : Agrees I J (chain x es)) (p : Trail x y es)
    (small : Tiny I g es) : Tiny J g es := by
  intro e m
  obtain ⟨l,r⟩ := member_arc p m
  rw [eq _ l _ r]
  exact small e m

theorem Agrees.directed [DecidableEq V] (eq : Agrees I J (chain x es)) (gp : 0 ≤ g)
    (p : Pieces x y qs es) (tiny : Tiny I g es) (sp : Sparse I g K (chain x es))
    (len : es.length ≤ n) :
    ∃ ps, Directed J g n K x y qs es ps :=
  Carve.directed gp p (eq.tiny (pieces_path p) tiny) (eq.sparse sp) len

namespace Scales
variable {p E q d : Nat} {R : Rat} (s : Scales p (variationFactor q) E)
    {vs : List V} {a₀ : V} {J₀ : Instance (Node V (subdivisions d))}

theorem restricted [DecidableEq V] (deep : s.depth ≤ d) (ep : 0 < E)
    (light : AllLight I a₀ R q d vs) (seg : List.IsInfix (route x y xs) vs)
    (sm : Strip.Small I a₀ R (route x y xs))
    (center : ∀ z ∈ route x y xs, I.d x z ≤ (settingFor q d R).width)
    (pos : 0 < R) (lim : Strip.Limited I a₀ R vs) (path : Pieces x y qs (steps x y xs))
    (count : 2*qs.length+1 ≤ p) (simple : (route x y xs).Nodup)
    (same : Agrees (subdivide I (subdivisions d)) J₀
      (route (.inl x) (.inl y) (via (subdivisions d) x y xs))) :
    let n := subdivisions d
    let es := steps (.inl x) (.inl y) (via n x y xs)
    ∃ w ∈ proposals J₀ s.maximum,
      Valid J₀ (s.mesh R) (tolerance E R) (s.limit R) s.D s.H (hops I n) s.maximum
        (.inl x) (.inl y) (lifted n qs) es w ∧
      total (metric J₀) w.links ≤ tolerance E R := by
  rw [← chain_steps] at same
  have gp := Rat.le_of_lt (s.mesh_pos pos)
  obtain ⟨ps,t⟩ := same.directed gp (via_path _ path)
    (tiny_light seg sm (Rat.le_of_lt pos) lim (s.fine_common deep pos))
    (sparse_light light seg sm center _ (s.room_samples deep) (by rw [s.threshold_mesh]; exact Rat.le_refl))
    (fits_hops I _ simple)
  have amount : 2*(lifted (subdivisions d) qs).length+1 ≤ p := by
    rw [lifted,List.length_map]; exact count
  have diam : 4*radius s.D s.H (s.mesh R)+16*s.mesh R ≤ s.limit R :=
    by rw [s.geometry]; exact Rat.le_refl
  obtain ⟨w,m,valid,bill⟩ := t.proposal (s.volume _ amount) s.fits s.pos
    (Rat.le_of_lt (s.mesh_pos pos)) diam (s.limit_nn pos) (s.capacity pos ep)
  exact ⟨w,m,valid,s.price pos ep amount bill⟩

end Scales

end Orienteering.Discount.Carve
