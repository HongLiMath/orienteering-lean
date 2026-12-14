import Orienteering.CarveRange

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


omit [DecidableEq V] in
theorem Agrees.trans {J H : Instance V} (a : Agrees I J xs) (b : Agrees J H xs) :
    Agrees I H xs := fun _ u _ v => (b _ u _ v).trans (a _ u _ v)

open Growth.Completion.Restricted.Series.Landmarks

namespace Scales
variable {E q d slots : Nat} {R : Rat} (s : Scales slots (variationFactor q) E)
    {vs : List V}

omit [DecidableEq V] in
theorem bounded (deep : 32*s.depth ≤ d) (pos : 0 < R) (light : AllLight I a₀ R q d vs)
    (sub : List.IsInfix (route x y xs) vs) (sm : Strip.Small I a₀ R (route x y xs))
    (center : ∀ z ∈ route x y xs, I.d x z ≤ (settingFor q d R).width) :
    let n := subdivisions d
    let J := subdivide I n
    let c := clip J (.inl a₀) (.inl x) q R
    ∀ z ∈ route (.inl x) (.inl y) (via n x y xs), J.d (.inl x) z + spacing q d R ≤ c.B := by
  have sp := sparse_light light sub sm center (subdivisions d)
    (s.room_samples (show s.depth ≤ d by omega)) (g := s.mesh R) (by rw [s.threshold_mesh]; exact Rat.le_refl)
  rw [chain_steps] at sp
  intro n J c z m
  have be := first_bound sp (Rat.le_of_lt (s.mesh_pos pos)) z m
  rw [← s.threshold_mesh] at be
  have l := (s.spacing_le deep pos).1
  have eq : c.B = threshold q R + R := clip_eq _ _ _ _ pos
  change J.d (.inl x) z ≤ _ at be
  rw [eq]
  grind

end Scales

theorem Chart.construct (c : Chart V) (net : Nets c.I t b xs S P)
    (room : ∀ z ∈ xs, c.I.d c.x z + t ≤ c.B)
    (l : c.x ∈ xs) (r : y ∈ xs) (bad : Grid.bad c.I c.a (c.x,y)) :
    Nets c.metric t b xs S P ∧ Agrees c.I c.metric xs ∧ Grid.bad c.metric c.a (c.x,y) ∧
    c.metric.d c.a y - c.metric.d c.a c.x = c.I.d c.a y - c.I.d c.a c.x := by
  have close (z) (m : z ∈ xs) : c.I.d c.x z ≤ c.B := by
    have := room z m
    have := net.clock
    grind
  have eq : c.metric.d c.a y - c.metric.d c.a c.x = c.I.d c.a y - c.I.d c.a c.x := by
    rw [c.offset (close _ l),c.offset (close _ r)]
    grind
  refine ⟨c.nets net room,fun _ u _ v => c.same (close _ u) (close _ v),?_,eq⟩
  change 2*(c.metric.d c.a y - c.metric.d c.a c.x) < c.metric.d c.x y
  rw [eq,c.same (close _ l) (close _ r)]
  exact bad

end Orienteering.Discount.Carve
