import Orienteering.CarveChartPair
import Orienteering.BandPieces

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
variable {E q d slots : Nat} {R : Rat} {vs : List V}

/-- All selected pairs use the same prize interpolation. The table depends
on the bound on the number of pieces, not on the chosen pairs. -/
theorem many_window (s : Scales slots (variationFactor q) E) (ep : 256 ≤ E) (pos : 0 < R)
    (nd : vs.Nodup) (lim : Strip.Limited I a₀ R vs)
    (light : AllLight I a₀ R q s.fineDepth vs)
    (sub : List.IsInfix (route x y xs) vs) (sm : Strip.Small I a₀ R (route x y xs))
    (center : ∀ z ∈ route x y xs, I.d x z ≤ (settingFor q s.fineDepth R).width)
    (sel : Band.Selection I a₀ R (route x y xs) qs)
    (count : 2*qs.length+1 ≤ slots)
    (want : δ ≤ Transport.span I qs/2 - 33*tolerance E R) :
    ∃ w ∈ s.library I a₀ R x y,
      reward I x y xs ≤ reward I x y w ∧
      length I x y w ≤ 2*length I x y xs - (I.d a₀ y - I.d a₀ x) - δ := by
  have localLim : Strip.Limited I a₀ R (route x y xs) := by
    obtain ⟨l,r,e⟩ := sub
    rw [← e] at lim
    exact Strip.limit_right (Strip.limit_left lim)
  have path := sel.simultaneous pos localLim
  have deep := s.deep
  let d := s.fineDepth
  let n := subdivisions d
  let J := subdivide I n
  let c := clip J (.inl a₀) (.inl x) q R
  obtain ⟨S,ms,P,mp,net⟩ := s.nets deep light sub sm center pos lim
  let f := s.localMetric c.metric c.a c.x S d R
  let part := route (.inl x) (.inl y) (via n x y xs)
  have room := s.bounded deep pos light sub sm center
  have close (z) (m : z ∈ part) : c.I.d c.x z ≤ c.B := by
    have bd := room z m
    have nn := net.clock
    change c.I.d c.x z + spacing q d R ≤ c.B at bd
    grind
  have fresh : Nets f.I f.t (s.spacing₂ R) part f.S P := c.nets net room
  have agree : Agrees J c.metric part := fun _ l _ r => c.same (close _ l) (close _ r)
  have cmp := agree.trans (f.agrees fresh)
  have low : s.depth ≤ s.fineDepth := by omega
  obtain ⟨w,mw,valid,cheap⟩ := s.restricted low (by omega) light sub sm center pos lim
    path count (nd.sublist sub.sublist) cmp
  have m : w ∈ proposals J s.maximum := mw
  let e : Trial (Node V n) := ⟨.inl x,.inl y,S,P,w⟩
  have trial : e ∈ s.trials I d := List.mem_flatMap.mpr ⟨(x,y),pairs_mem.mpr
    ⟨I.complete _,I.complete _⟩,List.mem_flatMap.mpr ⟨S,ms,List.mem_flatMap.mpr ⟨P,mp,
      List.mem_map.mpr ⟨w,m,rfl⟩⟩⟩⟩
  let inc : V → Node V n := Sum.inl
  have embed (u : V) (m : u ∈ route x y xs) : inc u ∈ part := (via_mem ..).mpr m
  have same (u) (mu : u ∈ route x y xs) (v) (mv : v ∈ route x y xs) :
      f.J.d (inc u) (inc v) = I.d u v :=
    (cmp _ (embed u mu) _ (embed v mv)).trans (original I n u v)
  have diff (u) (mu : u ∈ route x y xs) (v) (mv : v ∈ route x y xs) :
      f.J.d f.origin (inc v) - f.J.d f.origin (inc u) = I.d a₀ v - I.d a₀ u := by
    have up := embed u mu
    have vp := embed v mv
    rw [f.shifted_diff (f.covers fresh up) (f.covers fresh vp)]
    change c.metric.d c.a (inc v) - c.metric.d c.a (inc u) = _
    rw [c.offset_diff (close _ up) (close _ vp)]
    change J.d (.inl a₀) (inc v) - J.d (.inl a₀) (inc u) = _
    simp only [J,inc,original]
  obtain ⟨sizes,spaced,bad,eq⟩ := sel.transfer localLim same diff
  let rs := qs.map (Band.send inc)
  have expense := Band.used s pos (show rs.length ≤ slots by simp only [rs,List.length_map]; omega) sizes
  have l := Strip.endpoints (Strip.route_ends (.inl x) (.inl y) (via n x y xs))
  have wit : Trial.Inside c.metric c.a d R (via n x y xs) (hops I n) e s rs δ := by
    refine ⟨?_,expense,?_,cheap,f.shifted_diff (f.covers fresh l.1) (f.covers fresh l.2),
      f.inside_setup fresh rfl ⟨R,sizes,spaced⟩ bad (s.protection deep pos c.metric c.a c.x S) valid⟩
    · change f.J.d (.inl x) (.inl y) ≤ _
      rw [cmp _ l.1 _ l.2,show J = subdivide I n from rfl, original]
      exact s.span_bound (by omega) deep pos light sub sm center
    change δ ≤ Transport.span f.J (qs.map (Band.send inc))/2 - 33*tolerance E R
    rwa [eq]
  refine s.inside_returned (rs:=rs) ep pos trial rfl rfl ⟨wit,close,?_⟩
  apply Eq.trans (c.offset_diff (close _ l.1) (close _ l.2))
  change J.d (.inl a₀) (.inl y) - J.d (.inl a₀) (.inl x) = _
  simp only [J,original]

theorem window_list (s : Scales 3 (variationFactor q) E) (ep : 256 ≤ E) (pos : 0 < R)
    (nd : vs.Nodup) (lim : Strip.Limited I a₀ R vs)
    (light : AllLight I a₀ R q s.fineDepth vs)
    (sub : List.IsInfix (route x y xs) vs) (sm : Strip.Small I a₀ R (route x y xs))
    (center : ∀ z ∈ route x y xs, I.d x z ≤ (settingFor q s.fineDepth R).width)
    (pair : (u,v) ∈ Grid.pairs (route x y xs)) (bad : Grid.bad I a₀ (u,v))
    (_dist : I.d u v ≤ R) (want : δ ≤ I.d u v/2 - 33*tolerance E R) :
    ∃ w ∈ s.library I a₀ R x y,
      reward I x y xs ≤ reward I x y w ∧
      length I x y w ≤ 2*length I x y xs - (I.d a₀ y - I.d a₀ x) - δ := by
  have sel : Band.Selection I a₀ R (route x y xs) [(u,v)] := by
    exact ⟨fun e m => (List.mem_singleton.mp m).symm ▸ pair,
      fun e m => (List.mem_singleton.mp m).symm ▸ bad,by simp [Transport.Separated]⟩
  apply s.many_window ep pos nd lim light sub sm center sel (Nat.le_refl 3)
  rwa [singleton_span]

end Scales

end Orienteering.Discount.Carve
