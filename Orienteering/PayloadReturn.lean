import Orienteering.PayloadMix

namespace Orienteering.Growth.Completion.Payload
open DP Prune Param Restricted Restricted.Series
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s : State V}
  {x y z i j : V} {fs : List (Frame V)} {f w : Wood V} {b : Plan V}
  {xs ys vs : List V} {es H G : Pairs V} {l r η : Rat} {m n k h : Nat} {e : DP.Arc V}

theorem release (h : fs.length ≤ 3*I.vertices.length)
    {ps : List (V → Bool)} (mem : e ∈ Return.release I b fs s xs ps) :
    e.emit.length ≤ capAt b.n b.gaps.length I.vertices.length b.H.length := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    rw [Return.release] at mem
    rcases List.mem_append.mp mem with a|a
    · exact entries h (List.mem_of_mem_take a)
    exact ih a

theorem expansions (h : fs.length ≤ 3*I.vertices.length)
    (mem : e ∈ Return.expansions I b fs s) :
    e.emit.length ≤ capAt b.n b.gaps.length I.vertices.length b.H.length := by
  obtain ⟨_,_,a⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,_,u⟩ := List.mem_flatMap.mp a
  exact release h u

theorem table (lo : 0 ≤ l) (ord : l ≤ r) (mem : e ∈ Return.table I A b l r η m) :
    e.emit.length ≤ capAt b.n b.gaps.length I.vertices.length b.H.length := by
  have ht := Growth.length_bound I A (Rat.le_trans lo ord)
  simp only [Return.table,List.mem_append] at mem
  rcases mem with ((a|a)|a)|a
  · exact expansions (Growth.length_bound I A lo) a
  · exact mixed lo ord a
  · obtain ⟨_,_,u⟩ := List.mem_flatMap.mp a
    exact release ht u
  exact expansions ht a

theorem mono_cap (n g N : Nat) {h k : Nat} (le : h ≤ k) :
    capAt n g N h ≤ capAt n g N k := mono_size _ _ le (by omega)

theorem variants (h : fs.length ≤ 3*I.vertices.length)
    (l₁ : b.H.length ≤ n) (l₂ : H.length ≤ n)
    (mem : e ∈ candidatesFor I b H fs s) :
    e.emit.length ≤ capAt b.n b.gaps.length I.vertices.length n := by
  obtain ⟨_,_,a⟩ := List.mem_flatMap.mp mem
  rcases List.mem_append.mp a with left|right
  · exact Nat.le_trans (entries h left) (mono_cap _ _ _ l₁)
  obtain ⟨_,_,r⟩ := List.mem_flatMap.mp right
  rcases List.mem_append.mp r with r|r
  · exact Nat.le_trans (entries h r) (mono_cap _ _ _ l₂)
  exact Nat.le_trans (entries h r) (mono_cap _ _ _ l₂)

def Bounded (ms : Moves V) (n : Nat) :=
  ∀ p ∈ ms, p.1.length ≤ n ∧ p.2.length ≤ n

theorem offered {ms : Moves V} (lo : 0 ≤ l) (h : Bounded ms n)
    (mem : e ∈ Series.offers I A b l ms) :
    e.emit.length ≤ capAt b.n b.gaps.length I.vertices.length n := by
  obtain ⟨p,m,inside⟩ := List.mem_flatMap.mp mem
  exact variants (b:=Virtual.reroute b p.1) (H:=p.2) (Growth.length_bound I A lo) (h p m).1 (h p m).2 inside

theorem menu {ms : Moves V} (lo : 0 ≤ l) (ord : l ≤ r) (h : Bounded ms n)
    (last : H.length ≤ n) (mem : e ∈ Series.menu I A b l r η m ms H) :
    e.emit.length ≤ capAt b.n b.gaps.length I.vertices.length n := by
  rcases List.mem_append.mp mem with a|a
  · exact offered lo h a
  exact Nat.le_trans (table (b:=Virtual.reroute b H) lo ord a) (mono_cap _ _ _ last)

end Orienteering.Growth.Completion.Payload
