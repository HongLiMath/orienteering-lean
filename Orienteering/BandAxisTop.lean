import Orienteering.BandAxisUpper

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

variable {e : V × V} {q : V → Rat}

variable {P Q : V → Bool} {base : Book V} {ps : List (Part V)}

omit [DecidableEq V] in
theorem top_at_most (nn : 0 ≤ ρ) (bd : ∀ t ∈ js, Growth.upper t.data limit ≤ ρ) :
    top limit js ≤ ρ := by
  induction js with
  | nil => exact nn
  | cons v vs ih =>
    obtain ⟨l,r⟩ := List.forall_mem_cons.mp bd
    simp only [top]
    split
    · exact ih r
    exact l

theorem top_book (c : Parameters) (I : Instance V) (a b : V) (g : Rat) (nn : 0 ≤ β)
    (base : Book V) (empty : base.queries = []) (lim : Rat) :
    top lim (includeAll c I a b base g β nn).tasks ≤ Growth.upper I lim := by
  refine top_at_most (Growth.peak_nonneg ..) ?_
  intro t mt
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mt
  simp only [includeAll,empty,List.nil_append,allQueries] at mq
  obtain ⟨i,_,m⟩ := List.mem_flatMap.mp mq
  obtain ⟨j,_,m'⟩ := List.mem_flatMap.mp m
  obtain ⟨y,_,r⟩ := List.mem_flatMap.mp m'
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp r
  exact upper_data c I (base.states I a b) i j a y g nn w lim

def coreJobs (I J : Instance V) (w : Guess V) :=
  [job I (fun _ => true), job J w.fixed]

theorem core_top (cap : top limit js ≤ Growth.upper I limit) (J : Instance V) (w : Guess V) :
    top limit js ≤ top limit (coreJobs I J w) :=
  Rat.le_trans cap (top_bound limit (j := job I (fun _ => true)) (.head _))

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
