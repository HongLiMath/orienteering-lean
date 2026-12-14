import Orienteering.BinaryMarkScan

namespace Orienteering.Binary

namespace Marks
open Bits Growth Geometry Discount
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k b j c l m w n i h t N : Nat} {V : Type} [DecidableEq V]
    {I J : Instance V} {T U : Tables V} {B R η L g lam : Rat} {p q a : Fraction}
    {xs ys zs pins flags : List V} {A : V → Bool} {orig u v z : V}
    {H K es qs : List (V × V)} {e : V × V} {Z : Zone V} {d : Landmark.Settings V}
open Flow (Charge Matches)
variable {z₀ : Input V} {bs : List (Discount.Block V)} {ss : List (Charge V)}
    {r : Charge V} {s : Discount.Block V} {ps : List (V × V)}
variable {ts us vs : List (Trip V)} {log : List (Landmark.Entry V)}
    {fs : List (Frame V)} {f : Landmark.Proposal V} {ans : Landmark.Result V}

omit [DecidableEq V] in
theorem pair_length (ts us : List (Trip V)) :
    (arcs (Landmark.paired ts us)).length ≤ (arcs ts).length + (arcs us).length := by
  induction ts generalizing us with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    cases us with
    | nil => exact Nat.zero_le _
    | cons a us =>
      have e := ih us
      simp only [Landmark.paired,arcs,List.flatMap_cons,List.length_append,Landmark.back_len] at *
      omega

omit [DecidableEq V] in
theorem insert_length (log : List (Landmark.Entry V)) (us : List (Trip V)) :
    (arcs (Landmark.insertTrips log us)).length ≤
      (arcs (Landmark.hits log)).length + (arcs us).length := by
  induction log generalizing us with
  | nil => exact Nat.zero_le _
  | cons e log ih =>
    obtain ⟨a,_|t⟩ := e
    · cases us with
      | nil => exact Nat.zero_le _
      | cons s us =>
        have e := ih us
        simp only [Landmark.insertTrips,Landmark.hits,List.filterMap_cons,arcs,List.flatMap_cons,
          List.length_append] at *
        omega
    have e := ih us
    simp only [Landmark.insertTrips,Landmark.hits,List.filterMap_cons,arcs,List.flatMap_cons,
      List.length_append] at *
    omega

omit [DecidableEq V] in
theorem tour_length (u v : V) (ts : List (Trip V)) :
    (arcs (Landmark.tour u v ts)).length = (arcs ts).length + 1 := by
  simp [Landmark.tour,arcs]

theorem used_length (h : Data k T I B) (d : Landmark.Settings V) (cheap : Bool)
    (H : List (V × V)) (l : qs.length ≤ j) :
    (arcs (Landmark.hits (Landmark.ledger I d cheap H qs))).length ≤ j*k := by
  have e := (Evaluation.log_hits I d cheap 0 H qs).2
  simp only [Evaluation.log_eq] at e
  exact Nat.le_trans e (Nat.mul_le_mul l h.size)

theorem pass_lengths (h : Data k T I B) (d : Landmark.Settings V) (l : qs.length ≤ j) :
    let lg := Landmark.ledger I d true [] qs
    let ts := Landmark.hits lg
    (Landmark.served ts).length ≤ j ∧ (Landmark.misses lg).length ≤ j ∧
      (arcs ts).length ≤ j*k := by
  have e := Evaluation.pass_size I d 0 l
  simp only [Evaluation.log_eq] at e
  exact ⟨e.1,e.2.1,Nat.le_trans e.2.2 (Nat.mul_le_mul_left _ h.size)⟩

end Marks

end Orienteering.Binary
