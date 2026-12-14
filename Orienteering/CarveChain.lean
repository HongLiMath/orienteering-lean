import Orienteering.CarveBorder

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

variable {a b₀ : V} {R' : Rat} {loS hiS : Strip.State V} {o : List V}

theorem cut_many {last : V} (ep : 16777216 ≤ E) (pos : 0 < R')
    (good : other.Nodup) (limited : Strip.Limited I a R' other)
    (light : AllLight I a R' q s.fineDepth other) (short : ¬ Distant I a q s.fineDepth R' other)
    (ed : Strip.Ends (Strip.loc a b₀ loS) last vs) (nd : vs.Nodup)
    (lim : Strip.Limited I a R' vs) (sub : Strip.past I a loS ⊆ Strip.past I a hiS)
    (inside : Strip.Inside I a loS hiS vs) (seg : List.IsInfix vs other)
    (sm : Strip.Small I a R' vs) (edge : Grid.fee I a R' last (Strip.loc a b₀ hiS) = 0) :
    FundedStrip I a b₀ (s.draft I a b₀ R') R' (charge I R') loS hiS vs := by
  induction hk : vs.length using Nat.strongRecOn generalizing vs loS hiS last with
  | ind k ih =>
    by_cases cut : Separates I a R' vs
    · obtain ⟨xs,x,y,ys,rfl,pre,post,safe⟩ := cut
      obtain ⟨le,re⟩ := Strip.restrict_ends ed
      obtain ⟨lnd,rnd,_⟩ := List.nodup_append.mp nd
      obtain ⟨small₁,small₂,free⟩ := split_small sm
      have left : Strip.Inside I a loS (.after x y) (xs++[x]) := by
        intro v m
        exact ⟨(inside v (List.mem_append.mpr (.inl m))).1,(Strip.side_iff I a x y v).mpr (pre v m)⟩
      have right : Strip.Inside I a (.after x y) hiS (y::ys) := by
        intro v m
        exact ⟨fun hv => post v m ((Strip.side_iff I a x y v).mp hv),
          (inside v (List.mem_append.mpr (.inr m))).2⟩
      have ml := left x (List.mem_append.mpr (.inr (.head _)))
      have mr := right y (.head _)
      have sl : Strip.past I a loS ⊆ Strip.past I a (.after x y) := Strip.nested I x ml.1 ml.2
      have sr : Strip.past I a (.after x y) ⊆ Strip.past I a hiS := Strip.nested_right I y mr.2 mr.1
      have lk : (xs++[x]).length < k := by simp only [List.length_append,List.length_cons] at hk ⊢; omega
      have rk : (y::ys).length < k := by simp only [List.length_append,List.length_cons] at hk ⊢; omega
      have prefix_seg : List.IsInfix (xs++[x]) ((xs++[x])++y::ys) := ⟨[],_,rfl⟩
      have suffix_seg : List.IsInfix (y::ys) ((xs++[x])++y::ys) :=
        ⟨xs++[x],[],by simp⟩
      have L := ih _ lk (loS:=loS) (hiS:=.after x y) (last:=x) le lnd (Strip.limit_left lim)
        sl left (prefix_seg.trans seg) small₁ free rfl
      have U := ih _ rk (loS:=.after x y) (hiS:=hiS) (last:=last) re rnd (Strip.limit_right lim)
        sr right (suffix_seg.trans seg) small₂ edge rfl
      exact join_at nd safe L U
    exact s.irreducible ep pos good limited light seg ed sm sub inside edge short cut

end Scales

end Orienteering.Discount.Carve
