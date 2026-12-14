import Orienteering.BandTrace

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Growth.Completion.Restricted.Series.Landmarks Growth.Completion.Restricted.Series.Loops Transport
variable [DecidableEq V] {q E slots : Nat} {B W : Rat}
    {s : Scales slots (variationFactor q) E}
variable {bs : List (Row V)} {ps : List (List V)} {i j : V} {b : Row V}

theorem cost_bound (i j : V) (pos : 0 < R)
    (nd : ys.Nodup) (lim : Strip.Limited I a R ys)
    (gap : (bs.map Row.pairs).Pairwise (Apart I a (Band.spacing R H k)))
    (rows : ∀ b ∈ bs, Trace s I a R H k ys b) :
    2*(length I i j (itinerary bs) + (I.d a j - I.d a i)) +
      span I (bs.map Row.pairs).flatten ≤
      4*length I i j ys + (bs.length:Rat)*(66*Scales.tolerance E R) := by
  induction bs generalizing ys j with
  | nil =>
    have le := bridge I a i j ys
    change 2*(I.d i j + _) + 0 ≤ 4*length I i j ys + ((0:Nat):Rat)*_
    grind
  | cons b bs ih =>
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp gap
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp rows
    obtain ⟨xs,⟨pre,post,rfl⟩,z,_,_,_,price⟩ := first
    have pnd := (List.nodup_append.mp (List.nodup_append.mp nd).1).1
    have plim := Strip.limit_left (Strip.limit_left lim)
    have m := z b.x (.head _)
    rw [List.append_assoc,route,List.cons_append] at nd lim tail
    have lead := ih b.x pnd plim rest (fun c mc =>
      (tail c mc).restrict pos nd lim m (before _ (List.mem_map.mpr ⟨c,mc,rfl⟩)))
    have restCost := bridge I a b.y j post
    have eq : span I (((b::bs).map Row.pairs).flatten) =
        span I b.pairs + span I (bs.map Row.pairs).flatten := by
      rw [List.map_cons,List.flatten_cons]
      exact total_append ..
    have half : span I b.pairs/2*2 = span I b.pairs := Rat.div_mul_cancel (by decide)
    clear nd lim rows ih gap before tail pnd plim m z rest
    rw [itinerary_cons,via,via,length,eq,List.length_cons,Rat.natCast_add,Rat.add_mul]
    grind

theorem Account.walk (pos : 0 < R) (nd : (route i j xs).Nodup)
    (lim : Strip.Limited I a R (route i j xs))
    (h : Account s I a R t H L k (route i j xs) qs bs ps) :
    total (value I) ps ≤ reward I i j (itinerary bs) ∧
    2*(length I i j (itinerary bs) + (I.d a j - I.d a i)) + span I qs ≤
      4*length I i j xs + (bs.length:Rat)*(66*Scales.tolerance E R) := by
  refine ⟨Rat.le_trans h.2.2.2.2.1 (h.1.pays pos (visited bs i j)),?_⟩
  have le := cost_bound i j pos nd lim h.1.2.2.2.1 (fun b m => (h.1.2.2.2.2 b m).trace)
  rwa [h.1.2.2.1,repeat_ends] at le

end Orienteering.Discount.Carve.Band
