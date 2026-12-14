import Orienteering.PayloadQuery

namespace Orienteering.Growth.Completion.Payload
open DP Prune Param Restricted Restricted.Series
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s : State V}
  {x y z i j : V} {fs : List (Frame V)} {f w : Wood V} {b : Plan V}
  {xs ys vs : List V} {es H G : Pairs V} {l r η : Rat} {m n k h : Nat} {e : DP.Arc V}

open Loops
variable {ps : List (Port V)} {ex : List (Proposal V)} {a t : V} {γ limit : Rat}
  {q : Query V} {g : Proposal V} {js : List Job}

def assembled (I : Instance V) (a t : V) (R γ : Rat) (ps : List (Port V)) (ex : List (Proposal V)) :=
  let d := withFields I a t γ (withScale I R ps [] [])
  (({d with extraWalks:=ex} : Draft V).makeBook I a t).network I a t

theorem network {R : Rat} (h : ∀ p ∈ ex, volume p ≤ n)
    (mem : e ∈ (assembled I a t R γ ps ex).arcs) :
    e.emit.length ≤ n + plainSize I.vertices.length + 2 := by
  let args := withScale I R ps [] []
  let d := withFields I a t γ args
  let book := ({d with extraWalks:=ex} : Draft V).makeBook I a t
  have sub : book.queries ⊆ fieldQueries I a t book.ports γ book.limit book.mesh :=
    fun {_} m => m
  change e ∈ (book.network I a t).arcs at mem
  obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mem
  apply Nat.le_trans (volume_le ..)
  apply Nat.add_le_add_right
  have has : p ∈ book.all := (List.mem_filter.mp mp).1
  rcases List.mem_append.mp has with left|right
  · exact Nat.le_trans (fixed (ps:=d.extraPorts) (I:=I) (a:=a) (t:=t) h left) (Nat.le_add_right ..)
  obtain ⟨q,m,hq⟩ := List.mem_flatMap.mp right
  exact Nat.le_trans (queries (sub m) hq) (Nat.le_add_left ..)

open Discount.Carve Discount.Carve.Band
variable {d E extra : Nat} {sc : Scales (extra+3) (variationFactor d) E} {R : Rat}

def windowSize (extra n : Nat) := (extra/2+1+1)*(n+2)

theorem trial (mem : xs ∈ Band.trial sc I a R x y) :
    xs.length ≤ windowSize extra I.vertices.length := by
  have le : I.vertices.length ≤ windowSize extra I.vertices.length := by
    rw [windowSize,Nat.succ_mul]
    omega
  rcases List.mem_append.mp mem with first|last
  · rcases List.mem_append.mp first with m|m
    · exact Nat.le_trans (sc.list_short I a x y R _ m).2 le
    exact routes_size m
  exact Nat.le_trans (Boundary.Whole.Expanded.schedule_short last) le

theorem window (mem : e ∈ (sc.windowNetwork I a t R).arcs) :
    e.emit.length ≤ windowSize extra I.vertices.length + plainSize I.vertices.length + 2 := by
  unfold Scales.windowNetwork at mem
  split at mem
  · refine network (ex:=sc.windowAdditions I a t R) (ps:=[]) (R:=R)
      (I:=I) (a:=a) (t:=t) (γ:=Scales.outside R) ?_ mem
    intro p h
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨j,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨y,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨w,m,rfl⟩ := List.mem_map.mp h
    have bound := trial (I:=Cuts.muted I (Scales.regionMask I a i j)) (sc:=sc)
      (a:=a) (R:=R) (x:=Strip.loc a t i) (y:=y) (xs:=w) m
    exact bound
  contradiction

end Orienteering.Growth.Completion.Payload
