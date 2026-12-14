import Orienteering.BandBridge

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Growth.Completion.Restricted.Series.Landmarks Growth.Completion.Restricted.Series.Loops Transport
variable [DecidableEq V] {q E slots : Nat} {B W : Rat}
    {s : Scales slots (variationFactor q) E}
variable {bs : List (Row V)} {ps : List (List V)} {i j : V} {b : Row V}

def Trace (s : Scales slots (variationFactor q) E) (I : Instance V) (a : V)
    (R H : Rat) (k : Nat) (ys : List V) (b : Row V) :=
  ∃ xs, List.IsInfix (route b.x b.y xs) ys ∧
    (∀ z ∈ route b.x b.y xs, Band.zone I a (margin R H k) b.pairs z = true) ∧
      LocalWalk s I a R H k b.pairs b.x b.y xs b.walk

theorem Represents.trace (h : Represents s I a R t H k ys b) :
    Trace s I a R H k ys b := by
  obtain ⟨xs,pre,post,_,_,eq,_,_,zone,_,w⟩ := h
  exact ⟨xs,⟨pre,post,eq.symm⟩,zone,w⟩

theorem Trace.restrict {pre post : List V} (pos : 0 < R)
    (nd : (pre++x::post).Nodup) (lim : Strip.Limited I a R (pre++x::post))
    (here : Band.zone I a (margin R H k) qs x = true)
    (other : Apart I a (Band.spacing R H k) qs b.pairs)
    (h : Trace s I a R H k (pre++x::post) b) :
    Trace s I a R H k pre b := by
  obtain ⟨xs,sub,z,w⟩ := h
  exact ⟨xs,earlier_infix (Rat.le_of_lt pos) nd lim sub
    (fun _ m => ordered_zones pos other here (z _ m)),z,w⟩

def itinerary (bs : List (Row V)) := bs.reverse.flatMap visits

omit [DecidableEq V] in
theorem itinerary_cons (b : Row V) (bs : List (Row V)) :
    itinerary (b::bs) = itinerary bs ++ route b.x b.y b.walk ++ [] := by
  simp only [itinerary,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,visits]

omit [DecidableEq V] in
theorem visited (bs : List (Row V)) (x y : V) :
    bs.flatMap visits ⊆ route x y (itinerary bs) := by
  intro v m
  obtain ⟨b,mb,h⟩ := List.mem_flatMap.mp m
  exact .tail _ (List.mem_append.mpr (.inl (List.mem_flatMap.mpr
    ⟨b,List.mem_reverse.mpr mb,h⟩)))

end Orienteering.Discount.Carve.Band
