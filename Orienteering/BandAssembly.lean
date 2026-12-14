import Orienteering.BandLeaf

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

variable {other : List V} {a b₀ : V} {R' : Rat} {loS hiS : Strip.State V} {o : List V}

theorem windowSplit {last : V} (ep : 16777216 ≤ E)
    (count : 536870912 ≤ extra/2+1) (size : Band.widthFor (extra/2+1) ≤ q) (pos : 0 < R')
    (good : other.Nodup) (limited : Strip.Limited I a R' other)
    (light : AllLight I a R' q s.fineDepth other) (short : ¬ s.Unpaid I a R' other)
    (ed : Strip.Ends (Strip.loc a b₀ loS) last vs) (nd : vs.Nodup)
    (lim : Strip.Limited I a R' vs) (sub : Strip.past I a loS ⊆ Strip.past I a hiS)
    (inside : Strip.Inside I a loS hiS vs) (seg : List.IsInfix vs other)
    (sm : Strip.Small I a R' vs) (edge : Grid.fee I a R' last (Strip.loc a b₀ hiS) = 0) :
    FundedStrip I a b₀ (s.windowDraft I a b₀ R') R' (charge I R') loS hiS vs := by
  induction hk : vs.length using Nat.strongRecOn generalizing vs loS hiS last with
  | ind k ih =>
    by_cases cut : CanSeparate I a R' vs
    · obtain ⟨xs,x,y,ys,z,rfl,pre,post,safe⟩ := cut
      obtain ⟨le,re⟩ := Strip.restrict_ends ed
      obtain ⟨lnd,rnd,_⟩ := List.nodup_append.mp nd
      obtain ⟨small₁,small₂,free⟩ := split_small sm
      have left : Strip.Inside I a loS (.after z y) (xs++[x]) := by
        intro v m
        exact ⟨(inside v (List.mem_append.mpr (.inl m))).1,(Strip.side_iff I a z y v).mpr (pre v m)⟩
      have right : Strip.Inside I a (.after z y) hiS (y::ys) := by
        intro v m
        exact ⟨fun hv => post v m ((Strip.side_iff I a z y v).mp hv),
          (inside v (List.mem_append.mpr (.inr m))).2⟩
      have ml := left x (List.mem_append.mpr (.inr (.head _)))
      have mr := right y (.head _)
      have sl : Strip.past I a loS ⊆ Strip.past I a (.after z y) := Strip.nested I x ml.1 ml.2
      have sr : Strip.past I a (.after z y) ⊆ Strip.past I a hiS := Strip.nested_right I y mr.2 mr.1
      have lk : (xs++[x]).length < k := by simp only [List.length_append,List.length_cons] at hk ⊢; omega
      have rk : (y::ys).length < k := by simp only [List.length_append,List.length_cons] at hk ⊢; omega
      have prefix_seg : List.IsInfix (xs++[x]) ((xs++[x])++y::ys) := ⟨[],_,rfl⟩
      have suffix_seg : List.IsInfix (y::ys) ((xs++[x])++y::ys) :=
        ⟨xs++[x],[],by simp⟩
      have L := ih _ lk (loS:=loS) (hiS:=.after z y) (last:=x) le lnd (Strip.limit_left lim)
        sl left (prefix_seg.trans seg) small₁ free rfl
      have U := ih _ rk (loS:=.after z y) (hiS:=hiS) (last:=last) re rnd (Strip.limit_right lim)
        sr right (suffix_seg.trans seg) small₂ edge rfl
      exact join_at nd safe L U
    exact s.windowIrreducible ep count size pos good limited light seg ed sm sub inside edge short cut

theorem windowAssemble (ep : 16777216 ≤ E)
    (count : 536870912 ≤ extra/2+1) (size : Band.widthFor (extra/2+1) ≤ q) (pos : 0 < R')
    (good : other.Nodup) (limited : Strip.Limited I a R' other)
    (light : AllLight I a R' q s.fineDepth other) (short : ¬ s.Unpaid I a R' other)
    (ed : Strip.Ends (Strip.loc a b₀ loS) (Strip.loc a b₀ hiS) vs) (nd : vs.Nodup)
    (lim : Strip.Limited I a R' vs) (sub : Strip.past I a loS ⊆ Strip.past I a hiS)
    (inside : Strip.Inside I a loS hiS vs) (seg : List.IsInfix vs other) :
    FundedStrip I a b₀ (s.windowDraft I a b₀ R') R' (charge I R') loS hiS vs := by
  induction hk : vs.length using Nat.strongRecOn generalizing vs loS hiS with
  | ind k ih =>
    rcases Strip.split_or_small I a R' vs with sm | ⟨xs,x,y,ys,rfl,big⟩
    · exact s.windowSplit ep count size pos good limited light short ed nd lim sub inside seg sm (self_fee ..)
    obtain ⟨le,re⟩ := Strip.restrict_ends ed
    obtain ⟨lnd,rnd,_⟩ := List.nodup_append.mp nd
    obtain ⟨pre,post,_⟩ := Strip.midpoint (by grind) lim big
    have left : Strip.Inside I a loS (.before x y) (xs++[x]) := by
      intro v m
      exact ⟨(inside v (List.mem_append.mpr (.inl m))).1,(Strip.side_iff I a x y v).mpr (pre v m)⟩
    have right : Strip.Inside I a (.after x y) hiS (y::ys) := by
      intro v m
      exact ⟨fun hv => post v m ((Strip.side_iff I a x y v).mp hv),
        (inside v (List.mem_append.mpr (.inr m))).2⟩
    have ml := left x (List.mem_append.mpr (.inr (.head _)))
    have mr := right y (.head _)
    have sl : Strip.past I a loS ⊆ Strip.past I a (.before x y) := Strip.nested I x ml.1 ml.2
    have sr : Strip.past I a (.after x y) ⊆ Strip.past I a hiS := Strip.nested_right I y mr.2 mr.1
    have lk : (xs++[x]).length < k := by simp only [List.length_append,List.length_cons] at hk ⊢; omega
    have rk : (y::ys).length < k := by simp only [List.length_append,List.length_cons] at hk ⊢; omega
    have prefix_seg : List.IsInfix (xs++[x]) ((xs++[x])++y::ys) := ⟨[],_,rfl⟩
    have suffix_seg : List.IsInfix (y::ys) ((xs++[x])++y::ys) :=
      ⟨xs++[x],[],by simp⟩
    have L := ih _ lk (loS := loS) (hiS := .before x y) le lnd (Strip.limit_left lim) sl left (prefix_seg.trans seg) rfl
    have U := ih _ rk (loS := .after x y) (hiS := hiS) re rnd (Strip.limit_right lim) sr right (suffix_seg.trans seg) rfl
    exact FundedStrip.join (by grind) lim big nd L U



def windowNetwork (I : Instance V) : Program.Builder V := fun a b R =>
  if 0 < R then (s.windowBook I a b R).network I a b else ⟨0,[]⟩

theorem windowFull (ep : 16777216 ≤ E)
    (count : 536870912 ≤ extra/2+1) (size : Band.widthFor (extra/2+1) ≤ q) (nd : (route a b₀ o).Nodup)
    (radius : Grid.Maximum I a (Grid.pairs (route a b₀ o)) R)
    (light : AllLight I a R q s.fineDepth (route a b₀ o))
    (short : ¬ s.Unpaid I a R (route a b₀ o)) :
    Decomposition I a b₀ (s.windowNetwork I a b₀ R) (Grid.size I) o R := by
  have pos := (Grid.Maximum.guessed I radius).2
  have ed : Strip.Ends (Strip.loc a b₀ .start) (Strip.loc a b₀ .finish) (route a b₀ o) :=
    Strip.route_ends a b₀ o
  have sub : Strip.past I a .start ⊆ Strip.past I a .finish := List.nil_subset _
  have inside : Strip.Inside I a .start .finish (route a b₀ o) :=
    fun z _ => ⟨List.not_mem_nil,I.complete z⟩
  obtain ⟨save,k,p,count,_,win⟩ := s.windowAssemble ep count size pos nd radius.bound light short
    ed nd radius.bound sub inside ⟨[],[],by simp⟩
  have len : (route a b₀ o).length ≤ Grid.size I := Nat.le_succ_of_le
    (nodup_bound _ _ nd (fun _ _ => I.complete _))
  have ge := win radius.hit
  have le := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr len)
    (Grid.unit_pos I (Rat.le_of_lt pos))
  rw [port_finish] at p
  rw [windowNetwork,if_pos pos]
  exact p.complete (charge_estimate I pos).1 (by grind) (by omega)

end Scales

end Orienteering.Discount.Carve
