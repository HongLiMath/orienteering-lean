import Orienteering.BandRegionsComponent

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

/-- The data for a window consist of its first vertex, the bounded
lists used to construct flow tasks, and its reversal pairs. The next
part specifies its last vertex. -/
inductive Part (V : Type) where
  | gap (ends : V × V)
  | win (start : V) (plan : Carve.Plan V) (devs : Pairs V)

def parts (I : Instance V) (M : Nat) :=
  let edges := pairsOf I.vertices I.vertices
  edges.map Part.gap ++ I.vertices.flatMap fun u =>
    (Carve.proposals I M).flatMap fun plan =>
      (words edges M).map (Part.win u plan)

def Short (M : Nat) : Part V → Prop
  | .gap _ => True
  | .win _ p ds => p.starts.length ≤ M ∧ p.keep.length ≤ M ∧ p.links.length ≤ M ∧ ds.length ≤ M

omit [DecidableEq V] in
theorem alphabet (I : Instance V) (M : Nat) (p : Part V) :
    p ∈ parts I M ↔ Short M p := by
  let edges := pairsOf I.vertices I.vertices
  have all : ∀ e : V × V, e ∈ edges := fun e => pairs_mem.mpr ⟨I.complete _,I.complete _⟩
  constructor
  · intro h
    rcases List.mem_append.mp h with m | m
    · obtain ⟨e,_,rfl⟩ := List.mem_map.mp m
      trivial
    obtain ⟨u,_,hp⟩ := List.mem_flatMap.mp m
    obtain ⟨q,mq,hq⟩ := List.mem_flatMap.mp hp
    obtain ⟨ds,md,rfl⟩ := List.mem_map.mp hq
    obtain ⟨s,k,l⟩ := Carve.proposal_size mq
    exact ⟨s,k,l,Landmark.word_length md⟩
  cases p with
  | gap ends => exact fun _ => List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,all ends,rfl⟩))
  | win start p ds =>
    rintro ⟨s,k,l,sz⟩
    have m : p ∈ Carve.proposals I M :=
      List.mem_flatMap.mpr ⟨p.starts,word_mem _ _ _ I.complete s,
        List.mem_flatMap.mpr ⟨p.keep,word_mem _ _ _ all k,
          List.mem_map.mpr ⟨p.links,word_mem _ _ _ all l,rfl⟩⟩⟩
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨start,I.complete _,
      List.mem_flatMap.mpr ⟨_,m,List.mem_map.mpr ⟨ds,word_mem _ _ _ all sz,rfl⟩⟩⟩))

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
