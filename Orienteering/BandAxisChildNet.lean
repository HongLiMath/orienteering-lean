import Orienteering.BandAxisTwoNets

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Series.Landmarks
variable {R W : Rat} {q k h : Nat} {xs ys pre post : List V} {u : V} {p : V → Prop}
  {r : Node V n} {z₀ : Node V n} {ds : List (Node V n)}

omit [DecidableEq V] in
theorem child_net {k' : Nat} (light : AllLight I a R q h vs)
    (lim : Strip.Limited I a R vs) (sm : Strip.Small I a R ys)
    (sub : List.IsInfix ys vs) (pos : 0 ≤ R) (nn : 0 ≤ W)
    (wide : 4*W+50*R ≤ (settingFor q h R).width)
    (tp : 0 ≤ t) (fine : 12*R ≤ ((n+1:Nat):Rat)*t)
    (quota : k+1 ≤ sampleQuota h) (large : threshold q R ≤ (k:Rat)*t)
    (rp : 0 ≤ rad) (coarse : 12*R ≤ ((n+1:Nat):Rat)*rad)
    (cap : k'+1 ≤ sampleQuota h) (enough : threshold q R ≤ (k':Rat)*rad)
    (once : ys.Nodup) (part : List.IsInfix ds (refined n ys)) (mem : z₀ ∈ ds) :
    let J := subdivide I n
    ∃ S P : List (Node V n), S.length ≤ k+1 ∧ P.length ≤ k'+1 ∧
      S ⊆ ds ∧ P ⊆ ds ∧ Cuts.Chains J t S ∧
      (∀ r ∈ S, Cuts.Nearby J rad P r) ∧
      ∀ r ∈ ds, J.d z₀ r ≤ W → Cuts.Nearby J t S r := by
  intro J
  have bounded : steps_le I (12*R) ys := by
    cases ys with
    | nil => trivial
    | cons => exact strip_fine pos (limited_infix lim sub) sm Rat.le_refl
  obtain ⟨x,xs,inf,_,cover,left,last⟩ :=
    enclose (by grind : 0 ≤ 12*R) bounded (part.subset mem) nn
  rcases last with rfl|⟨mid,y,rfl,right⟩
  · have contained : [.inl x] ⊆ ds := by
      have eq : z₀ = .inl x := List.mem_singleton.mp (cover z₀ (part.subset mem) (by rw [J.diag]; exact nn))
      rw [← eq]
      intro w m
      rw [List.mem_singleton.mp m]
      exact mem
    refine ⟨[.inl x],[.inl x],Nat.succ_le_succ (Nat.zero_le _),Nat.succ_le_succ (Nat.zero_le _),
      contained,contained,?_,?_,?_⟩
    · intro A all u m v k
      rw [List.mem_singleton.mp m,List.mem_singleton.mp k]
      exact .refl _
    · intro v m
      exact ⟨v,m,by rw [J.diag]; exact rp⟩
    intro r mr near
    refine ⟨_,.head _,?_⟩
    have eq : r = .inl x := List.mem_singleton.mp (cover r (part.subset mr) near)
    rw [eq,J.diag]
    exact tp
  have inf' : List.IsInfix (route x y mid) vs := inf.trans sub
  have small : Strip.Small I a R (route x y mid) := small_infix sm inf
  have width (u : V) (m : u ∈ route x y mid) : I.d x u ≤ (settingFor q h R).width :=
    Rat.le_trans (hull_width pos nn (limited_infix lim inf') left right u m) wide
  obtain ⟨u,us,localPart,core,hit⟩ :=
    trim_ball (refined_once n once).1 part (refined_infix n inf) mem nn cover
  have child := localPart.trans part
  have bound := limited_infix lim sub
  cases ys with
  | nil => simp [refined] at child
  | cons v ys =>
    apply two_nets tp rp _ _ localPart core hit
      (fun _ m l => sampled_cost light inf' small width m l) quota large cap enough
    · exact fine_infix (expand_fine (strip_fine pos bound sm fine)) child
    exact fine_infix (expand_fine (strip_fine pos bound sm coarse)) child

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
