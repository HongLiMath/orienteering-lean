import Orienteering.PayloadStep

namespace Orienteering.Growth.Completion.Payload
open DP Prune Param Restricted Restricted.Series
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s : State V}
  {x y z i j : V} {fs : List (Frame V)} {f w : Wood V} {b : Plan V}
  {xs ys vs : List V} {es H G : Pairs V} {l r η : Rat} {m n k h : Nat} {e : DP.Arc V}

theorem series (mem : e ∈ Mix.series I A b l r xs w f es) :
    e.emit.length ≤ size b.n b.gaps.length b.H.length (f.links.length+es.length+1) := by
  induction es generalizing f with
  | nil => contradiction
  | cons a es ih =>
    obtain ⟨u,v⟩ := a
    rw [Mix.series] at mem
    rw [List.length_cons]
    rcases List.mem_append.mp mem with here|tail
    · exact Nat.le_trans (step here) (mono_size _ _ (Nat.le_refl _) (by omega))
    have le := insert_le I f w u v
    exact Nat.le_trans (ih tail) (mono_size _ _ (Nat.le_refl _) (by omega))

theorem time (lo : 0 ≤ l) (ord : l ≤ r)
    (mem : e ∈ Mix.walk I A b l r η xs m) :
    e.emit.length ≤ capAt b.n b.gaps.length I.vertices.length b.H.length := by
  induction m with
  | zero => contradiction
  | succ n ih =>
    rw [Mix.walk] at mem
    rcases List.mem_append.mp mem with a|a
    · exact Nat.le_trans (series a) (mono_size _ _ (Nat.le_refl _)
        (Nat.add_le_add_right (Nat.add_le_add
          (Mix.size I A b.H lo ord _) (Mix.size I A b.H lo ord _)) _))
    exact ih a

theorem mixed (lo : 0 ≤ l) (ord : l ≤ r)
    (mem : e ∈ Mix.table I A b l r η m) :
    e.emit.length ≤ capAt b.n b.gaps.length I.vertices.length b.H.length := by
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp mem
  exact time lo ord h

theorem entries (h : fs.length ≤ 3*I.vertices.length)
    (mem : e ∈ b.entries I fs xs ys) :
    e.emit.length ≤ capAt b.n b.gaps.length I.vertices.length b.H.length := by
  exact Nat.le_trans ((b.entries_size ..).2 e mem).2
    (mono_size _ _ (Nat.le_refl _) (by omega))

theorem ordinary (lo : 0 ≤ l) (mem : e ∈ ordinaryList I A b l) :
    e.emit.length ≤ capAt b.n b.gaps.length I.vertices.length b.H.length := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
  let fs := (run I A l).periods
  let r := clip I b.H fs (inBlock I p)
  have le := real_bound I b.H fs r
  have lk : fs.length ≤ 3*I.vertices.length := Growth.length_bound I A lo
  exact Nat.le_trans (b.size I r (real I b.H fs r)) (mono_size _ _ (Nat.le_refl _) (by omega))

end Orienteering.Growth.Completion.Payload
