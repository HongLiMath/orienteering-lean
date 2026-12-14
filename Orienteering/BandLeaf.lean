import Orienteering.BandFund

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
    {vs o : List V} {finish : V}

variable {i j : Strip.State V} {other : List V}

/-- The vertex specifying the threshold need not be the physical
tail of the crossing edge. The next state still starts at y. -/
def CanSeparate (I : Instance V) (a : V) (R : Rat) (vs : List V) :=
  ∃ ls x y rs z, vs = (ls++[x])++y::rs ∧
    (∀ w ∈ ls++[x], Strip.leftOf I a z y w) ∧
    (∀ w ∈ y::rs, ¬ Strip.leftOf I a z y w) ∧
    (Strip.Hit I a R vs → Strip.Hit I a R (ls++[x]) ∨ Strip.Hit I a R (y::rs))

omit [DecidableEq V] in
theorem CanSeparate.of_midpoint (h : Separates I a₀ R vs) : CanSeparate I a₀ R vs := by
  obtain ⟨l,x,y,r,e⟩ := h
  exact ⟨l,x,y,r,x,e⟩

/-- An obstruction is local. It comes with actual affordable walks,
and with a strict prize deficit for every affordable trial. -/
def Unpaid (I : Instance V) (a : V) (R : Rat) (vs : List V) :=
  ∃ x y xs i j, List.IsInfix (route x y xs) vs ∧
    Strip.Small I a R (route x y xs) ∧
    (¬ Strip.Limited I a (outside R) (route x y xs)) ∧
    (¬ CanSeparate I a R (route x y xs)) ∧
    Strip.past I a i ⊆ Strip.past I a j ∧ Strip.Inside I a i j (route x y xs) ∧
    Band.Deficit s (muted I (regionMask I a i j)) a R x y xs

theorem unpaid_distant (h : s.Unpaid I a₀ R vs) : Distant I a₀ q s.fineDepth R vs := by
  obtain ⟨x,y,xs,_,_,seg,sm,dev,stuck,_,_,bad⟩ := h
  exact ⟨x,y,xs,seg,sm,dev,fun h => stuck (CanSeparate.of_midpoint h),bad.1⟩

theorem windowIrreducible (ep : 16777216 ≤ E)
    (count : 536870912 ≤ extra/2+1) (size : Band.widthFor (extra/2+1) ≤ q) (pos : 0 < R)
    (nd : vs.Nodup) (lim : Strip.Limited I a₀ R vs) (light : AllLight I a₀ R q s.fineDepth vs)
    (sub : List.IsInfix other vs)
    (ed : Strip.Ends (Strip.loc a₀ finish i) y other)
    (sm : Strip.Small I a₀ R other) (nested : Strip.past I a₀ i ⊆ Strip.past I a₀ j)
    (inside : Strip.Inside I a₀ i j other)
    (free : Grid.fee I a₀ R y (Strip.loc a₀ finish j) = 0)
    (short : ¬ s.Unpaid I a₀ R vs)
    (stuck : ¬ CanSeparate I a₀ R other) :
    FundedStrip I a₀ finish (s.windowDraft I a₀ finish R) R (charge I R) i j other := by
  have limited : Strip.Limited I a₀ R other := by
    obtain ⟨pre,post,e⟩ := sub
    rw [← e] at lim
    exact Strip.limit_right (Strip.limit_left lim)
  by_cases small : Strip.Limited I a₀ (outside R) other
  · obtain ⟨nn,lt⟩ := exterior_pos pos
    let args := s.windowDraft I a₀ finish R
    have collected : Collected I a₀ finish (args.makeBook I a₀ finish) R (charge I R)
        (portId I args i) (portId I args j) other := by
      apply collect_fields (s.windowScaled I a₀ finish pos) (s.windowReady I a₀ finish R) nn Rat.le_refl ed
        (nd.sublist sub.sublist) limited sm small
      · refine ⟨port_node ..,portId_valid ..,portId_valid ..,?_,?_⟩
        · unfold windowBook; rw [port_past,port_past]; exact nested
        unfold windowBook; rw [port_past,port_past]; exact inside
      · unfold windowBook
        rw [OrderedAt,port_past,port_past]
        obtain ⟨l,r⟩ := Strip.endpoints ed
        exact border_order nn (inside _ l).1 (inside _ r).2
      unfold windowBook
      rw [port_node]; exact free
    obtain ⟨save,k,p,c,paid⟩ := collected
    refine ⟨save,k,p,?_,paid,?_⟩
    · obtain ⟨_,rfl⟩ := ed.1
      rw [List.length_cons] at c ⊢
      omega
    rintro ⟨e,m,bad,h⟩
    exact False.elim (Rat.not_le.mpr lt (h ▸ small e m bad))
  rcases Cuts.split_ends ed with ⟨rfl,rfl⟩|⟨xs,rfl⟩
  · exact False.elim (small (by simp [Strip.Limited,Grid.pairs]))
  let mask := regionMask I a₀ i j
  have alt := Band.success_or_deficit (I:=muted I mask) s ep count size pos nd lim
    (mask_light mask pos lim light) sub (muted_small sm mask) small
  rcases alt with ok|unpaid
  · exact s.windowFund pos nd lim rfl free sub sm nested inside ok
  exact False.elim (short ⟨_,_,xs,i,j,sub,sm,small,stuck,nested,inside,unpaid⟩)

end Scales

end Orienteering.Discount.Carve
