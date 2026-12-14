import Orienteering.CarveLocal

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
variable {E q d : Nat} {R : Rat} (s : Scales 3 (variationFactor q) E)
    {vs : List V}

theorem localized_trial (wide : 2 ≤ q) (deep : 32*s.depth ≤ d) (ep : 0 < E)
    (nd : vs.Nodup) (hi : Grid.Maximum I a₀ (Grid.pairs vs) R)
    (light : AllLight I a₀ R q d vs) :
    let n := subdivisions d
    ∃ e ∈ s.trials I d, ∃ x y xs, List.IsInfix (route x y xs) vs ∧
      e.x = .inl x ∧ e.y = .inl y ∧
      let c := clip (subdivide I n) (.inl a₀) e.x q R
      Trial.Works c.metric (.inl a₀) d R (via n x y xs) (hops I n) e s ∧
      (∀ z ∈ route e.x e.y (via n x y xs), c.I.d c.x z ≤ c.B) ∧
      c.metric.d c.a e.y - c.metric.d c.a e.x = I.d a₀ y - I.d a₀ x := by
  obtain ⟨x,y,xs,sub,sm,close,bad,eq⟩ := maximum_window hi
  have pos := (Grid.Maximum.guessed I hi).2
  have big : 3*R ≤ (settingFor q d R).width :=
    Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
      (show 3 ≤ q+1 by omega)) (Rat.le_of_lt pos)
  have center := fun z m => Rat.le_trans (close z m) big
  obtain ⟨S,ms,P,mp,net⟩ := s.nets deep light sub sm center pos hi.bound
  let n := subdivisions d
  let J := subdivide I n

  let c := clip J (.inl a₀) (.inl x) q R
  let f := s.localMetric c.metric c.a c.x S d R
  have hit : Grid.bad J (.inl a₀) (.inl x,.inl y) := by
    simp only [Grid.bad,J,original]
    exact bad
  have l := Strip.endpoints (Strip.route_ends (.inl x) (.inl y) (via n x y xs))
  have room := s.bounded deep pos light sub sm center
  obtain ⟨fresh,agree,hbad,proj⟩ := c.construct net room l.1 l.2 hit
  have nets : Nets f.I f.t (s.spacing₂ R) (route c.x (.inl y) (via n x y xs)) f.S P := fresh
  have cmp := agree.trans (f.agrees nets)
  have low : s.depth ≤ d := by omega
  obtain ⟨w,mw,valid,cheap⟩ := s.restricted low ep light sub sm center pos hi.bound
    (reverse_whole x y xs) (Nat.le_refl 3) (nd.sublist sub.sublist) cmp
  have m : w ∈ proposals J s.maximum := mw
  have dist : c.metric.d c.x (.inl y) = R :=
    (agree _ l.1 _ l.2).trans ((original I n x y).trans eq)
  refine ⟨⟨.inl x,.inl y,S,P,w⟩,?_,x,y,xs,sub,rfl,rfl,
    s.prepare_trial deep pos fresh hbad dist valid cheap,?_,?_⟩
  · exact List.mem_flatMap.mpr ⟨(x,y),pairs_mem.mpr ⟨I.complete _,I.complete _⟩,
      List.mem_flatMap.mpr ⟨S,ms,List.mem_flatMap.mpr ⟨P,mp,
        List.mem_map.mpr ⟨w,m,rfl⟩⟩⟩⟩
  · intro z mz
    have bound := room z mz
    have := net.clock
    change J.d (.inl x) z + spacing q d R ≤ c.B at bound
    change J.d (.inl x) z ≤ c.B
    grind
  apply Eq.trans proj
  change J.d (.inl a₀) (.inl y) - J.d (.inl a₀) (.inl x) = _
  simp only [J,original]

end Scales

end Orienteering.Discount.Carve
