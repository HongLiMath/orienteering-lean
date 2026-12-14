import Orienteering.BandAxisWidth

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Series.Landmarks
variable {R W : Rat} {q k h : Nat} {xs ys pre post : List V} {u : V} {p : V → Prop}
  {r : Node V n}

variable {z₀ : Node V n}

/- All comparison vertices in the ball, including vertices introduced
by subdivision, are served by a single chain. -/
omit [DecidableEq V] in
theorem window_net {k' : Nat} (light : AllLight I a R q h vs)
    (lim : Strip.Limited I a R vs) (sm : Strip.Small I a R ys)
    (sub : List.IsInfix ys vs) (pos : 0 ≤ R) (nn : 0 ≤ W)
    (wide : 4*W+50*R ≤ (settingFor q h R).width)
    (tp : 0 ≤ t) (fine : 12*R ≤ ((n+1:Nat):Rat)*t)
    (quota : k ≤ sampleQuota h) (large : threshold q R ≤ (k:Rat)*t)
    (rp : 0 ≤ rad) (coarse : 12*R ≤ ((n+1:Nat):Rat)*rad)
    (cap : k' ≤ sampleQuota h) (enough : threshold q R ≤ (k':Rat)*rad)
    (mem : z₀ ∈ refined n ys) :
    let J := subdivide I n
    ∃ S P : List (Node V n), S.length ≤ k+1 ∧ P.length ≤ k'+1 ∧
      S ⊆ refined n ys ∧ P ⊆ refined n ys ∧ Cuts.Chains J t S ∧
      (∀ r ∈ S, Cuts.Nearby J rad P r) ∧
      ∀ r ∈ refined n ys, J.d z₀ r ≤ W → Cuts.Nearby J t S r := by
  intro J
  have bounded : steps_le I (12*R) ys := by
    cases ys with
    | nil => trivial
    | cons => exact strip_fine pos (limited_infix lim sub) sm Rat.le_refl
  obtain ⟨x,xs,inf,contained,cover,left,last⟩ :=
    enclose (by grind : 0 ≤ 12*R) bounded mem nn
  rcases last with rfl|⟨mid,y,rfl,right⟩
  · refine ⟨[.inl x],[.inl x],Nat.succ_le_succ (Nat.zero_le _),Nat.succ_le_succ (Nat.zero_le _),
      contained,contained,?_,?_,?_⟩
    · intro A all u m v k
      rw [List.mem_singleton.mp m,List.mem_singleton.mp k]
      exact .refl _
    · intro v m
      exact ⟨v,m,by rw [J.diag]; exact rp⟩
    intro r mr near
    refine ⟨_,.head _,?_⟩
    have eq : r = .inl x := List.mem_singleton.mp (cover r mr near)
    rw [eq,J.diag]
    exact tp
  have inf' : List.IsInfix (route x y mid) vs := inf.trans sub
  have small : Strip.Small I a R (route x y mid) := small_infix sm inf
  have width (u : V) (m : u ∈ route x y mid) : I.d x u ≤ (settingFor q h R).width :=
    Rat.le_trans (hull_width pos nn (limited_infix lim inf') left right u m) wide
  obtain ⟨S,listed,ss,ch,ok⟩ := light.another_scale inf' small width pos lim tp fine quota large
  obtain ⟨P,listed',ps,_,roots⟩ := light.another_scale inf' small width pos lim rp coarse cap enough
  refine ⟨S,P,Landmark.word_length listed,Landmark.word_length listed',
    List.Subset.trans ss.subset contained,List.Subset.trans ps.subset contained,ch,
    fun v m => roots v (ss.subset m),?_⟩
  exact fun r m h => ok _ (cover r m h)

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
