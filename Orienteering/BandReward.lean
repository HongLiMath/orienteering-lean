import Orienteering.BandJoint

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Growth.Completion.Restricted.Series.Landmarks Growth.Completion.Restricted.Series.Loops Transport
variable [DecidableEq V] {q E slots : Nat} {B W : Rat}
    {s : Scales slots (variationFactor q) E}
variable {bs : List (Row V)}

def visits (b : Row V) := route b.x b.y b.walk

def paid (I : Instance V) (a : V) (R H : Rat) (k : Nat) (b : Row V) :=
  (visits b).filter (Band.zone I a (margin R H k) b.pairs)

def earnings (I : Instance V) (a : V) (R H : Rat) (k : Nat) (b : Row V) :=
  reward (masked I a R H k b.pairs) b.x b.y b.walk

theorem equals_paid (I : Instance V) (a : V) (R H : Rat) (k : Nat) (b : Row V) :
    earnings I a R H k b = value I (paid I a R H k b) := by
  let p := Band.zone I a (margin R H k) b.pairs
  suffices ∀ vs, Orienteering.collect (Cuts.muted I p) (visits b) vs =
      Orienteering.collect I ((visits b).filter p) vs from this I.vertices
  intro vs
  induction vs with
  | nil => rfl
  | cons z vs ih =>
    rw [Orienteering.collect,Orienteering.collect,ih]
    change (if z ∈ visits b then (if p z then I.w z else 0) else 0) + _ = _
    by_cases m : z ∈ visits b <;> simp [List.mem_filter,m]

theorem joint_reward (pos : 0 < R)
    (gap : (bs.map Row.pairs).Pairwise (Apart I a (Band.spacing R H k))) :
    total (earnings I a R H k) bs ≤ value I (bs.flatMap visits) := by
  have claim : total (earnings I a R H k) bs ≤ value I (bs.flatMap (paid I a R H k)) := by
    induction bs with
    | nil =>
      suffices ∀ vs, Orienteering.collect I [] vs = 0 by
        change 0 ≤ Orienteering.collect I [] I.vertices
        rw [this]; exact Rat.le_refl
      intro vs
      induction vs with
      | nil => rfl
      | cons z vs ih => simp [Orienteering.collect,ih,Rat.zero_add]
    | cons b bs ih =>
      obtain ⟨h,rest⟩ := List.pairwise_cons.mp gap
      rw [total,List.flatMap_cons,equals_paid]
      have le := ih rest
      refine Rat.le_trans ?_ (disjoint_credit I (List.subset_append_left _ _) (List.subset_append_right _ _) ?_)
      · grind
      intro z m n
      obtain ⟨c,cm,cz⟩ := List.mem_flatMap.mp n
      exact Band.disjoint pos (h _ (List.mem_map.mpr ⟨c,cm,rfl⟩))
        (List.mem_filter.mp m).2 (List.mem_filter.mp cz).2
  refine Rat.le_trans claim (value_mono I ?_)
  intro z m
  obtain ⟨b,bm,mb⟩ := List.mem_flatMap.mp m
  exact List.mem_flatMap.mpr ⟨b,bm,(List.mem_filter.mp mb).1⟩

theorem Together.pays (pos : 0 < R) (h : Together s I a R t H k ys qs bs)
    (inc : bs.flatMap visits ⊆ xs) :
    total (earnings I a R H k) bs ≤ value I xs :=
  Rat.le_trans (joint_reward pos h.2.2.2.1) (value_mono I (fun _ m => inc m))

end Orienteering.Discount.Carve.Band
