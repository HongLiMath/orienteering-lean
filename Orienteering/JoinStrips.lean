import Orienteering.StripLines

namespace Orienteering
open DP

theorem Program.Joins.append {V : Type} {N : Program.Network V} {x y z : Nat}
    {xs ys : List (Slot V)} (l : Program.Joins N x y xs) (r : Program.Joins N y z ys) :
    Program.Joins N x z (xs++ys) := by
  induction l with
  | empty => exact r
  | next m _ ih => exact .next m (ih r)

namespace Strip
open Program Grid Prune.Path
variable {V : Type} {I : Instance V} [DecidableEq V] {P : Pool V} {a b x y : V}
    {R : Rat} {i j : State V} {xs ys vs : List V} {l r : List (Line V)}

theorem value_append (I : Instance V) (nd : (xs++ys).Nodup) :
    value I (xs++ys) = value I xs + value I ys := by
  have dis := (List.nodup_append.mp nd).2.2
  have lo := disjoint_credit I (xs := xs) (ys := ys) (zs := xs++ys)
    (fun _ h => List.mem_append.mpr (.inl h)) (fun _ h => List.mem_append.mpr (.inr h))
    (fun v h m => dis v h v m rfl)
  have hi := value_cover I (xs := xs++ys) (ys := xs) (zs := ys) (fun _ => List.mem_append.mp)
  grind

theorem Account.join (pos : 0 ≤ R) (lim : Limited I a R ((xs++[x])++y::ys))
    (big : 6*R < I.d a y - I.d a x) (nd : ((xs++[x])++y::ys).Nodup)
    (left : Account I P a b R i (.before x y) (xs++[x]) l)
    (right : Account I P a b R (.after x y) j (y::ys) r) :
    Account I P a b R i j ((xs++[x])++y::ys) (l++linkLine I a x y::r) := by
  have split := value_append I nd
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z m
    rcases List.mem_append.mp m with m | m
    · exact left.entries z m
    rcases List.mem_cons.mp m with rfl | m
    · exact link_verified I a x y
    · exact right.entries z m
  · have L := left.target
    have U := right.target
    unfold DP.target at L U ⊢
    rw [List.map_append,sum_append,List.map_cons,total,L,U,split]
    simp only [linkLine,slot,Rat.zero_add]
  · have L := left.gain
    have U := right.gain
    unfold hi at *
    rw [List.map_append,sum_append,List.map_cons,total,split]
    simp only [linkLine,slot,link]
    grind
  · rw [sum_append,total,left.ref,right.ref]
    simp only [linkLine,link,reference,step,loc]
    rw [along_join]
    grind
  · rw [sum_append,total,left.fees,right.fees,along_join,fee,if_pos big]
    simp only [linkLine,link]
    grind
  · have L := left.error
    have U := right.error
    rw [sum_append,total,List.length_append,Rat.natCast_add,Rat.add_mul]
    simp only [linkLine]
    grind
  · rw [sum_append,total]
    have := left.nonneg
    have := right.nonneg
    simp only [linkLine]; grind
  · intro hit
    rw [sum_append,total]
    simp only [linkLine]
    rcases (midpoint pos lim big).2.2 hit with here | there
    · have := left.saved here
      have := right.nonneg
      grind
    · have := left.nonneg
      have := right.saved there
      grind
  · rw [List.map_append,List.map_cons]
    apply left.joins.append
    apply Joins.next _ right.joins
    intro e m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨link_mem I P a b R x y,rfl,rfl⟩
  · have := left.count
    have := right.count
    rw [List.length_append,List.length_cons,List.length_append]
    omega

theorem assemble (serves : Serves I P) (pos : 0 < R)
    (ends : Ends (loc a b i) (loc a b j) vs) (nd : vs.Nodup)
    (lim : Limited I a R vs) (sub : past I a i ⊆ past I a j) (inside : Inside I a i j vs) :
    ∃ ls, Account I P a b R i j vs ls := by
  induction hk : vs.length using Nat.strongRecOn generalizing vs i j with
  | ind k ih =>
    rcases split_or_small I a R vs with sm | ⟨xs,x,y,ys,rfl,big⟩
    · exact small_account serves pos ends nd lim sm sub inside
    obtain ⟨le,re⟩ := restrict_ends ends
    obtain ⟨lnd,rnd,_⟩ := List.nodup_append.mp nd
    obtain ⟨pre,post,_⟩ := midpoint (by grind) lim big
    have left : Inside I a i (.before x y) (xs++[x]) := by
      intro v m
      exact ⟨(inside v (List.mem_append.mpr (.inl m))).1,(side_iff I a x y v).mpr (pre v m)⟩
    have right : Inside I a (.after x y) j (y::ys) := by
      intro v m
      exact ⟨fun hv => post v m ((side_iff I a x y v).mp hv),
        (inside v (List.mem_append.mpr (.inr m))).2⟩
    have ml := left x (List.mem_append.mpr (.inr (.head _)))
    have mr := right y (.head _)
    have sl : past I a i ⊆ past I a (.before x y) := nested I x ml.1 ml.2
    have sr : past I a (.after x y) ⊆ past I a j := nested_right I y mr.2 mr.1
    have lk : (xs++[x]).length < k := by simp only [List.length_append,List.length_cons] at hk ⊢; omega
    have rk : (y::ys).length < k := by simp only [List.length_append,List.length_cons] at hk ⊢; omega
    obtain ⟨l,L⟩ := ih _ lk (i := i) (j := .before x y) le lnd (limit_left lim) sl left rfl
    obtain ⟨r,U⟩ := ih _ rk (i := .after x y) (j := j) re rnd (limit_right lim) sr right rfl
    exact ⟨_,Account.join (by grind) lim big nd L U⟩

end Strip
end Orienteering
