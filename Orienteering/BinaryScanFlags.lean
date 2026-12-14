import Orienteering.BinaryQueryPoly

namespace Orienteering.Binary

namespace Queries
open Bits Growth Growth.Param
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation (Request Shape leftRings rightRings)
open Movement (Bundle)
variable {k m n b c j l i w h t N K D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B x y g η L : Rat} {p q : Fraction}
    {par : Parameters} {req : Request V} {entries : List (Request V)}
    {θ : Rat × Rat} {z : Bundle V} {js : List Forest.InputJob}
variable {u : Packet V} {us : List (Packet V)} {zs : List (Bundle V)}
    {steps : List (Rat × Rat)} {ok : ∃ I B, Data k u.input.table I B}
open Growth.Completion.Restricted.Series (Layout)
open Discount (Group Zone)
variable {A : V → Bool} {R : V × V → Bool} {vs : List V}
    {job : Group V} {jobs : List (Group V)} {d : Layout V} {β ρ : Rat} {a r : V}

def edgeList (vs : List V) (R : V × V → Bool) :=
  (pairs vs).filter R

omit [DecidableEq V] in
theorem scan_edges (h : I.vertices.length ≤ k) (R : V × V → Bool) :
    Forest.Flags (k*k) (edgeList I.vertices R) R := by
  constructor
  · refine Nat.le_trans (List.length_filter_le ..) ?_
    rw [pairs,pair_count]
    exact Nat.mul_le_mul h h
  · intro v
    have m : v ∈ pairs I.vertices :=
      List.mem_flatMap.mpr ⟨v.1,I.complete _,List.mem_map.mpr ⟨v.2,I.complete _,rfl⟩⟩
    simp only [edgeList,List.mem_filter,m,true_and]

def names (vs : List V) (f : V → Option V) := vs.map fun x => (x,f x)

theorem name_at (x : V) (m : x ∈ vs) (f : V → Option V) :
    ((names vs f).lookup x).join = f x := by
  induction vs with
  | nil => simp at m
  | cons a vs ih =>
    by_cases e : x = a
    · subst a
      simp [names]
    · have z := ih ((List.mem_cons.mp m).resolve_left e)
      have h : (x == a) = false := beq_eq_false_iff_ne.mpr e
      simpa only [names,List.map_cons,List.lookup,h] using z

def gapData (vs : List V) (s : Discount.Gap.Slot V) :=
  GapData.mk s.l s.r (vs.filter s.low) (vs.filter s.high)

theorem gap_slot (h : I.vertices.length ≤ k) (s : Discount.Gap.Slot V) :
    (gapData I.vertices s).slot = s := by
  have l := funext (Flow.flag_bit (Forest.flags_list h s.low))
  have r := funext (Flow.flag_bit (Forest.flags_list h s.high))
  simp only [GapData.slot,gapData,l,r]

end Queries

end Orienteering.Binary
