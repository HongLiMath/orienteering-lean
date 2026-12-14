import Orienteering.CarveMask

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
variable {E q d extra : Nat} {R : Rat} (s : Scales (extra+3) (variationFactor q) E)
    {vs : List V} {finish : V} {i j : Strip.State V} {other : List V}


theorem fund_many (ep : 16777216 ≤ E) (pos : 0 < R)
    (nd : vs.Nodup) (lim : Strip.Limited I a₀ R vs) (light : AllLight I a₀ R q s.fineDepth vs)
    (left : Strip.loc a₀ finish i = x) (free : Grid.fee I a₀ R y (Strip.loc a₀ finish j) = 0)
    (sub : List.IsInfix (route x y xs) vs) (sm : Strip.Small I a₀ R (route x y xs))
    (nested : Strip.past I a₀ i ⊆ Strip.past I a₀ j)
    (inside : Strip.Inside I a₀ i j (route x y xs))
    (center : ∀ z ∈ route x y xs, I.d x z ≤ (settingFor q s.fineDepth R).width)
    (sel : Band.Selection I a₀ R (route x y xs) qs) (size : 2*qs.length+1 ≤ extra+3)
    (want : δ ≤ Transport.span I qs/2 - 33*tolerance E R)
    (nn : 0 ≤ δ) (hit : Strip.Hit I a₀ R (route x y xs) → required I R ≤ δ) :
    FundedStrip I a₀ finish (s.draft I a₀ finish R) R (charge I R) i j (route x y xs) := by
  obtain ⟨w,m,re,le⟩ := s.selected ep pos nd lim light left sub sm inside center sel size want
  let args := s.draft I a₀ finish R
  let B := args.makeBook I a₀ finish
  have node : B.node I a₀ finish (portId I args i) = x := (port_node ..).trans left
  have mem := s.add_mem m
  have comp := direct_component (book:=B) (i₀:=portId I args i) (i₁:=portId I args j)
    x y xs w (charge I R) mem (portId_valid ..) node
    (by unfold B; rw [port_past,port_past]; exact nested) re le
  have part : WithinStrip I a₀ R x y xs := by
    refine ⟨nd.sublist sub.sublist,?_,sm⟩
    obtain ⟨pre,post,e⟩ := sub
    rw [← e] at lim
    exact Strip.limit_right (Strip.limit_left lim)
  have short := part.zero (Rat.le_of_lt pos)
  have edge : Grid.fee I a₀ R y (B.node I a₀ finish (portId I args j)) = 0 := by
    unfold B
    rw [port_node]; exact free
  have extra := Rat.mul_nonneg (Rat.natCast_nonneg (a:=(route x y xs).length))
    (Grid.unit_pos I (Rat.le_of_lt pos))
  have portion : Portion I a₀ finish B R (charge I R) (portId I args i) (portId I args j)
      (route x y xs) δ 1 := by
    rw [← node] at comp short ⊢
    exact short_portion comp short edge
  refine ⟨δ,1,portion,by simp [route]; omega, Rat.add_nonneg nn extra,?_⟩
  intro has
  exact Rat.le_trans (hit has) (by grind)

theorem fund (ep : 16777216 ≤ E) (pos : 0 < R)
    (nd : vs.Nodup) (lim : Strip.Limited I a₀ R vs) (light : AllLight I a₀ R q s.fineDepth vs)
    (left : Strip.loc a₀ finish i = x) (free : Grid.fee I a₀ R y (Strip.loc a₀ finish j) = 0)
    (sub : List.IsInfix (route x y xs) vs) (sm : Strip.Small I a₀ R (route x y xs))
    (nested : Strip.past I a₀ i ⊆ Strip.past I a₀ j)
    (inside : Strip.Inside I a₀ i j (route x y xs))
    (center : ∀ z ∈ route x y xs, I.d x z ≤ (settingFor q s.fineDepth R).width)
    (pair : (u,v) ∈ Grid.pairs (route x y xs)) (bad : Grid.bad I a₀ (u,v))
    (_dist : I.d u v ≤ R) (want : δ ≤ I.d u v/2 - 33*tolerance E R)
    (nn : 0 ≤ δ) (hit : Strip.Hit I a₀ R (route x y xs) → required I R ≤ δ) :
    FundedStrip I a₀ finish (s.draft I a₀ finish R) R (charge I R) i j (route x y xs) := by
  have sel : Band.Selection I a₀ R (route x y xs) [(u,v)] := by
    exact ⟨fun e m => (List.mem_singleton.mp m).symm ▸ pair,
      fun e m => (List.mem_singleton.mp m).symm ▸ bad,by simp [Transport.Separated]⟩
  exact s.fund_many ep pos nd lim light left free sub sm nested inside center sel
    (by change 3 ≤ extra+3; omega) (by rwa [singleton_span]) nn hit

end Scales

end Orienteering.Discount.Carve
