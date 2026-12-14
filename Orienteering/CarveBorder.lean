import Orienteering.CarveFund
import Orienteering.CarveSplit
import Orienteering.BandGain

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


/-- A short-step segment which still has a significant deviation, but
does not fit in a single sampled ball. -/
def Distant (I : Instance V) (a : V) (q d : Nat) (R : Rat) (vs : List V) :=
  ∃ x y xs, List.IsInfix (route x y xs) vs ∧ Strip.Small I a R (route x y xs) ∧
    (¬ Strip.Limited I a (outside R) (route x y xs)) ∧
    (¬ Separates I a R (route x y xs)) ∧
    ∃ z ∈ route x y xs, (settingFor q d R).width < I.d x z

omit [DecidableEq V] in
theorem exceeds (h : ¬ Strip.Limited I a₀ (outside R) vs) :
    ∃ u v, (u,v) ∈ Grid.pairs vs ∧ Grid.bad I a₀ (u,v) ∧ outside R < I.d u v := by
  apply Classical.byContradiction
  intro no
  apply h
  rintro ⟨u,v⟩ mem bad
  exact Rat.not_lt.mp (fun lt => no ⟨u,v,mem,bad,lt⟩)

omit [DecidableEq V] in
theorem window_pairs (pos : 0 < R) (small : ¬ Strip.Limited I a₀ (outside R) vs)
    (extra : Nat) :
    let k := extra/2+1
    ∃ qs ∈ Band.choices I k, Band.Packed I a₀ R (outside R) k vs qs ∧
      2*qs.length+1 ≤ extra+3 ∧ outside R < Transport.span I qs ∧
      (Strip.Hit I a₀ R vs → R ≤ Transport.span I qs) := by
  intro k
  have choose : ∃ e ∈ Band.significant I a₀ (outside R) vs,
      Strip.Hit I a₀ R vs → I.d e.1 e.2 = R := by
    by_cases hit : Strip.Hit I a₀ R vs
    · obtain ⟨e,m,b,d⟩ := hit
      exact ⟨e,Band.significant_iff.mpr ⟨m,b,by rw [d]; exact (exterior_pos pos).2⟩,fun _ => d⟩
    obtain ⟨u,v,m,b,lt⟩ := exceeds small
    exact ⟨(u,v),Band.significant_iff.mpr ⟨m,b,lt⟩,fun h => False.elim (hit h)⟩
  obtain ⟨e,m,d⟩ := choose
  have seed : [e] ⊆ Band.significant I a₀ (outside R) vs := by simpa using m
  obtain ⟨qs,p,inc⟩ := Band.choose (Rat.le_of_lt pos) seed (show [e].length ≤ k from Nat.succ_pos _)
    (by simp [Transport.Separated])
  have h := p.size
  have gain := Band.sum_member I (inc (.head _))
  have lt := (Band.significant_iff.mp m).2.2
  exact ⟨qs,(Band.listed I e.1 e.2 h).1,p,by unfold k at h; omega,by grind,
    fun hit => by rw [← d hit]; exact gain⟩

theorem irreducible (ep : 16777216 ≤ E) (pos : 0 < R)
    (nd : vs.Nodup) (lim : Strip.Limited I a₀ R vs) (light : AllLight I a₀ R q s.fineDepth vs)
    (sub : List.IsInfix other vs)
    (ed : Strip.Ends (Strip.loc a₀ finish i) y other)
    (sm : Strip.Small I a₀ R other) (nested : Strip.past I a₀ i ⊆ Strip.past I a₀ j)
    (inside : Strip.Inside I a₀ i j other)
    (free : Grid.fee I a₀ R y (Strip.loc a₀ finish j) = 0)
    (short : ¬ Distant I a₀ q s.fineDepth R vs)
    (stuck : ¬ Separates I a₀ R other) :
    FundedStrip I a₀ finish (s.draft I a₀ finish R) R (charge I R) i j other := by
  have limited : Strip.Limited I a₀ R other := by
    obtain ⟨pre,post,e⟩ := sub
    rw [← e] at lim
    exact Strip.limit_right (Strip.limit_left lim)
  by_cases small : Strip.Limited I a₀ (outside R) other
  · obtain ⟨nn,lt⟩ := exterior_pos pos
    let args := s.draft I a₀ finish R
    have collected : Collected I a₀ finish (args.makeBook I a₀ finish) R (charge I R)
        (portId I args i) (portId I args j) other := by
      apply collect_fields (s.scaled I a₀ finish pos) (s.ready I a₀ finish R) nn Rat.le_refl ed
        (nd.sublist sub.sublist) limited sm small
      · refine ⟨port_node ..,portId_valid ..,portId_valid ..,?_,?_⟩
        · unfold book; rw [port_past,port_past]; exact nested
        unfold book; rw [port_past,port_past]; exact inside
      · unfold book
        rw [OrderedAt,port_past,port_past]
        obtain ⟨l,r⟩ := Strip.endpoints ed
        exact border_order nn (inside _ l).1 (inside _ r).2
      unfold book
      rw [port_node]; exact free
    obtain ⟨save,k,p,c,paid⟩ := collected
    refine ⟨save,k,p,?_,paid,?_⟩
    · obtain ⟨_,rfl⟩ := ed.1
      rw [List.length_cons] at c ⊢
      omega
    rintro ⟨e,m,bad,h⟩
    exact False.elim (Rat.not_le.mpr lt (h ▸ small e m bad))
  have long := short
  obtain ⟨rest,h⟩ := ed.1
  cases rest with
  | nil =>
    rw [h] at small
    exact False.elim (small (by simp [Strip.Limited,Grid.pairs]))
  | cons z rs =>
    obtain ⟨pre,l⟩ := ed.2
    cases pre with
    | nil => rw [h] at l; simp at l
    | cons b xs =>
      rw [h,List.cons_append] at l
      obtain ⟨rfl,tail⟩ := List.cons.inj l
      rw [tail] at h
      change other = route _ _ xs at h
      subst other
      have center : ∀ w ∈ route (Strip.loc a₀ finish i) (y) xs,
          I.d (Strip.loc a₀ finish i) w ≤ (settingFor q s.fineDepth R).width := by
        intro w m
        exact Rat.not_lt.mp (fun lt => long ⟨_,_,xs,sub,sm,small,stuck,w,m,lt⟩)
      obtain ⟨qs,_,p,count,lt,protect⟩ := window_pairs pos small extra
      have cap := toll_small ep pos
      have half : Transport.span I qs/2*2 = Transport.span I qs := Rat.div_mul_cancel (by decide)
      by_cases hit : Strip.Hit I a₀ R (route (Strip.loc a₀ finish i) y xs)
      · have gain := protect hit
        have base : R/2*2 = R := Rat.div_mul_cancel (by decide)
        have room := Rat.le_trans (charge_estimate I pos).2.2 cap.2
        exact s.fund_many (δ:=required I R) ep pos nd lim light rfl free sub sm nested inside
          center p.toSelection count (by grind) (charge_estimate I pos).2.1 (fun _ => Rat.le_refl)
      have base : outside R/2*2 = outside R := Rat.div_mul_cancel (by decide)
      exact s.fund_many (δ:=0) ep pos nd lim light rfl free sub sm nested inside center
        p.toSelection count (by grind) Rat.le_refl (fun h => False.elim (hit h))

end Scales

end Orienteering.Discount.Carve
