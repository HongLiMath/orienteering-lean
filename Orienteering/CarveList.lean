import Orienteering.CarveTrial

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
variable {E q d : Nat} {R : Rat} {vs : List V}
section
variable {slots : Nat} (s : Scales slots (variationFactor q) E)

def trials (I : Instance V) (d : Nat) :=
  let n := subdivisions d
  (pairsOf I.vertices I.vertices).flatMap fun ends =>
    (Refine.samples I n (sampleQuota d)).flatMap fun S =>
      (Refine.samples I n (32*s.samples)).flatMap fun P =>
        (proposals (subdivide I n) s.maximum).map fun w =>
          Trial.mk (.inl ends.1) (.inl ends.2) S P w

end

variable (s : Scales 3 (variationFactor q) E)
/-- A single list works for all comparison paths, all multipliers,
and all radii on this instance. -/
theorem trial_exists (wide : 2 ≤ q) (deep : 32*s.depth ≤ d) (ep : 0 < E)
    (nd : vs.Nodup) (hi : Grid.Maximum I a₀ (Grid.pairs vs) R)
    (light : AllLight I a₀ R q d vs) :
    let n := subdivisions d
    ∃ e ∈ s.trials I d, ∃ x y xs, List.IsInfix (route x y xs) vs ∧
      e.x = .inl x ∧ e.y = .inl y ∧
      Trial.Works (subdivide I n) (.inl a₀) d R (via n x y xs) (hops I n) e s := by
  obtain ⟨x,y,xs,sub,sm,close,bad,eq⟩ := maximum_window hi
  have pos := (Grid.Maximum.guessed I hi).2
  have big : 3*R ≤ (settingFor q d R).width :=
    Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
      (show 3 ≤ q+1 by omega)) (Rat.le_of_lt pos)
  have center := fun z m => Rat.le_trans (close z m) big
  obtain ⟨S,ms,P,mp,net⟩ := s.nets deep light sub sm center pos hi.bound
  let n := subdivisions d
  let J := subdivide I n
  let f := s.localMetric J (.inl a₀) (.inl x) S d R
  have nets : Nets f.I f.t (s.spacing₂ R) (route (.inl x) (.inl y) (via n x y xs)) f.S P := net
  have low : s.depth ≤ d := by omega
  obtain ⟨w,mw,valid,cheap⟩ := s.restricted low ep light sub sm center pos hi.bound
    (reverse_whole x y xs) (Nat.le_refl 3) (nd.sublist sub.sublist) (f.agrees nets)
  have m : w ∈ proposals J s.maximum := mw
  have hit : Grid.bad J (.inl a₀) (.inl x,.inl y) := by
    simp only [Grid.bad,J,original]
    exact bad
  have dist : J.d (.inl x) (.inl y) = R := (original I n x y).trans eq
  refine ⟨⟨.inl x,.inl y,S,P,w⟩,?_,x,y,xs,sub,rfl,rfl,
    s.prepare_trial deep pos net hit dist valid cheap⟩
  exact List.mem_flatMap.mpr ⟨(x,y),pairs_mem.mpr ⟨I.complete _,I.complete _⟩,
    List.mem_flatMap.mpr ⟨S,ms,List.mem_flatMap.mpr ⟨P,mp,
      List.mem_map.mpr ⟨w,m,rfl⟩⟩⟩⟩

end Scales

end Orienteering.Discount.Carve
