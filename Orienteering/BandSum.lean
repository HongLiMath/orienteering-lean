import Orienteering.BandReward

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Growth.Completion.Restricted.Series.Landmarks Growth.Completion.Restricted.Series.Loops Transport
variable [DecidableEq V] {q E slots : Nat} {B W : Rat}
    {s : Scales slots (variationFactor q) E}
variable {bs : List (Row V)} {ps : List (List V)}

def cost (I : Instance V) (a : V) (b : Row V) :=
  length I b.x b.y b.walk + (I.d a b.y - I.d a b.x)

def Covers (I : Instance V) (a : V) (R t : Rat) (ys : List V) (ps : List (List V)) (b : Row V) :=
  ∃ xs, route b.x b.y xs ∈ ps ∧
    ∀ f ∈ significant I a t ys, ∀ e ∈ b.pairs,
      Near I a R f e → f ∈ Grid.pairs (route b.x b.y xs)

omit [DecidableEq V] in
theorem ordered_zones {us ws : List (V × V)}
    (pos : 0 < R) (h : Apart I a (Band.spacing R H k) us ws)
    (left : Band.zone I a (margin R H k) us x = true)
    (right : Band.zone I a (margin R H k) ws y = true) : I.d a y + R < I.d a x := by
  obtain ⟨e,m,le⟩ := ((zone_iff _).mp left).1
  obtain ⟨f,n,hi⟩ := ((zone_iff _).mp right).2
  have := h e m f n
  unfold Band.spacing at this
  grind

theorem sum_rows (pos : 0 < R)
    (gap : (bs.map Row.pairs).Pairwise (Apart I a (Band.spacing R H k)))
    (reps : ∀ b ∈ bs, Represents s I a R t H k ys b) :
    ∃ ps : List (List V), ps.length = bs.length ∧
      (∀ p ∈ ps, List.IsInfix p ys) ∧ ps.Pairwise (Later I a R) ∧
      (∀ p ∈ ps, ∀ z ∈ p, ∃ b ∈ bs, Band.zone I a (margin R H k) b.pairs z = true) ∧
      (∀ b ∈ bs, Band.Covers I a R t ys ps b) ∧
      total (value I) ps ≤ total (earnings I a R H k) bs ∧
      total (Band.cost I a) bs + span I (bs.map Row.pairs).flatten/2 ≤
        2*total (Strip.along I.d) ps + (bs.length:Rat)*(33*Scales.tolerance E R) := by
  induction bs with
  | nil =>
    refine ⟨[],rfl,by simp,by simp,by simp,by simp,Rat.le_refl,?_⟩
    simp only [List.map_nil,List.flatten_nil,span,total,List.length_nil]
    grind
  | cons b bs ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp reps
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp gap
    obtain ⟨ps,len,sub,order,keep,cover,credit,paid⟩ := ih rest tail
    obtain ⟨xs,pre,post,l,r,eq,_,_,onPath,inside,_,_,rewarded,price⟩ := first
    have seg : List.IsInfix (route b.x b.y xs) ys := ⟨pre,post,eq.symm⟩
    refine ⟨route b.x b.y xs::ps,by simp [len],List.forall_mem_cons.mpr ⟨seg,sub⟩,
      List.pairwise_cons.mpr ⟨?_,order⟩,?_,
      List.forall_mem_cons.mpr ⟨⟨xs,.head _,inside⟩,?_⟩,?_,?_⟩
    · intro p m z mz v mv
      obtain ⟨c,cm,h⟩ := keep p m v mv
      exact ordered_zones pos (before _ (List.mem_map.mpr ⟨c,cm,rfl⟩)) (onPath z mz) h
    · intro p m z mz
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨b,.head _,onPath _ mz⟩
      obtain ⟨c,cm,h⟩ := keep _ m _ mz
      exact ⟨c,.tail _ cm,h⟩
    · intro c m
      obtain ⟨o,mem,h⟩ := cover c m
      exact ⟨o,.tail _ mem,h⟩
    · change value I (route b.x b.y xs) ≤ earnings I a R H k b at rewarded
      rw [total,total]
      grind
    have eq : span I (((b::bs).map Row.pairs).flatten) =
        span I b.pairs + span I (bs.map Row.pairs).flatten := by
      rw [List.map_cons,List.flatten_cons]
      exact total_append ..
    change Band.cost I a b + span I b.pairs/2 ≤
      2*length I b.x b.y xs + 33*Scales.tolerance E R at price
    rw [eq,total,total,Strip.route_length,List.length_cons,Rat.natCast_add,Rat.add_mul]
    grind

end Orienteering.Discount.Carve.Band
