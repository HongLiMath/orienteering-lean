import Orienteering.LandmarkSlice

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

variable {r : Settings V} (ok : Valid I r x)

open Growth.Completion (onPath)
variable {pins : List V} {us vs : List (Trip V)}

variable {xs ys zs : List V}

open Growth.Completion (unit credit)
open Batch (pin)
variable {s : Growth.State V} {F : List (Frame V)} {ρ : Rat} {out : Result V}

variable {B δ κ τ : Rat} {q : Trip V} {z₀ : V} {a c : List (Trip V)}


def snip (q : Trip V) (ts : List (Trip V)) (p : V × Pairs V × Pairs V) : Result V :=
  ([⟨q.src,q.src,p.2.1 ++ [(p.1,q.src)]⟩],⟨q.src,q.src,(q.src,p.1)::p.2.2⟩::ts)

structure Chopped (I : Instance V) (Z : Zone V) (pins : List V) (D B : Rat)
    (ts : List (Trip V)) (out : Result V) : Prop where
  left : Rings Z pins out.1
  right : Rings Z pins out.2
  cover : arcs ts ⊆ arcs out.1 ++ arcs out.2
  count : out.1.length + out.2.length ≤ ts.length + 1
  size : (arcs out.1).length + (arcs out.2).length ≤ (arcs ts).length + 2
  lo : B ≤ total (metric I) (arcs out.1)
  hi : total (metric I) (arcs out.1) ≤ B+2*D
  cost : total (metric I) (arcs out.1) + total (metric I) (arcs out.2) ≤
      total (metric I) (arcs ts) + 2*D

omit [DecidableEq V] in
theorem snip_spec (h : Narrow I Z D) (good : Rings Z pins (q::ts))
    {p : V × Pairs V × Pairs V} (s : Sliced I Z D B q.src q.src q.arcs p) :
    Chopped I Z pins D B (q::ts) (snip q ts p) := by
  obtain ⟨m,a,_,_,legal⟩ := good q (.head _)
  have close := h p.1 q.src s.allowed a
  have open' := h q.src p.1 a s.allowed
  have pos := I.nonneg p.1 q.src
  have la : Z.Legal p.2.1 := fun e k => legal e (by rw [← s.all]; exact List.mem_append.mpr (.inl k))
  have lb : Z.Legal p.2.2 := fun e k => legal e (by rw [← s.all]; exact List.mem_append.mpr (.inr k))
  constructor
  · intro v j
    obtain rfl := List.mem_singleton.mp j
    refine ⟨m,a,rfl,s.left.append (.cons (.nil _)),legal_join la ?_⟩
    intro e k
    obtain rfl := List.mem_singleton.mp k
    exact Bool.and_eq_true_iff.mpr ⟨s.allowed,a⟩
  · intro v j
    rcases List.mem_cons.mp j with rfl | j
    · refine ⟨m,a,rfl,.cons s.right,?_⟩
      intro e k
      rcases List.mem_cons.mp k with rfl | k
      · exact Bool.and_eq_true_iff.mpr ⟨a,s.allowed⟩
      exact lb _ k
    exact good v (.tail _ j)
  · intro e k
    simp only [snip,arcs,List.flatMap_cons,List.flatMap_nil,List.mem_append,List.mem_cons,
      List.not_mem_nil,← s.all] at k ⊢
    grind
  · simp [snip]; omega
  · simp only [snip,arcs,List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_cons,
      List.length_nil,← s.all]
    omega
  · have := s.lo
    simp only [snip,arcs,List.flatMap_cons,List.flatMap_nil,List.append_nil,total_append,total,metric]
    unfold metric at *; grind
  · have := s.hi
    simp only [snip,arcs,List.flatMap_cons,List.flatMap_nil,List.append_nil,total_append,total,metric]
    unfold metric at *; grind
  simp only [snip,arcs,List.flatMap_cons,List.flatMap_nil,List.append_nil,← s.all,total_append,total,metric]
  grind

end Orienteering.Discount.Landmark
