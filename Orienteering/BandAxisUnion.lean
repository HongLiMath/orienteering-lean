import Orienteering.BandAxisJoin

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {s : Settings V} {w : Guess V} {p : V → Rat} {R : Rat} {J : Instance V}

variable {i j : Nat} {ports : List (Port V)} {b : V} {L : DP.Labels V}

variable {c : Parameters} {book : Book V} {save : Rat}

variable {f A : V → Bool} {S : List V} {u : V} {j₀ : Group V}

variable {gs hs : List (Group V)} {as' bs' : Group V → Pairs V}
    {ds : Pairs V} {d₀ : Layout V}

omit [DecidableEq V] in
theorem Served.change (h : Served I A anchors g κ α n gs es as')
    (eq : ∀ j ∈ gs, bs' j = as' j) :
    Served I A anchors g κ α n gs es bs' := by
  refine ⟨h.loc,h.apart,h.skip,?_,
    ⟨h.margin.terminals,h.margin.vet,h.margin.near,?_⟩,?_⟩
  · intro j m
    rw [eq j m]
    exact h.comp j m
  · intro j m
    rw [eq j m]
    exact h.margin.room j m
  rw [agree_flat eq]
  exact h.inside

omit [DecidableEq V] in
theorem Served.join (l : Served I A anchors g κ α n gs es as')
    (r : Served I A anchors g κ α n hs ds bs')
    (sep : ∀ u ∈ gs, ∀ v ∈ hs, Batch.Apart u v) :
    ∃ walks, Served I A anchors g κ α n (gs++hs) (es++ds) walks := by
  classical
  let use := fun j => if j ∈ gs then as' j else bs' j
  have a := l.change (bs' := use) (fun _ m => if_pos m)
  have b := r.change (bs' := use) (fun _ m => if_neg (no_repeat l sep _ m))
  refine ⟨use,List.forall_mem_append.mpr ⟨a.loc,b.loc⟩,
    List.pairwise_append.mpr ⟨a.apart,b.apart,sep⟩,
    List.forall_mem_append.mpr ⟨a.skip,b.skip⟩,List.forall_mem_append.mpr ⟨a.comp,b.comp⟩,
    ⟨List.forall_mem_append.mpr ⟨a.margin.terminals,b.margin.terminals⟩,
      List.forall_mem_append.mpr ⟨a.margin.vet,b.margin.vet⟩,
      List.forall_mem_append.mpr ⟨a.margin.near,b.margin.near⟩,
      List.forall_mem_append.mpr ⟨a.margin.room,b.margin.room⟩⟩,?_⟩
  intro f nn symm
  rw [List.flatMap_append,total_append,total_append]
  have l₀ := a.inside f nn symm
  have r₀ := b.inside f nn symm
  grind

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
