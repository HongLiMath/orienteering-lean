import Orienteering.BinaryPlainPacket

namespace Orienteering.Binary

namespace Plain
open Bits Growth
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Param
variable {k b j c l m w n i h t N : Nat} {V : Type} [DecidableEq V]
    {I J : Instance V} {T U : Tables V} {B R η L g : Rat} {p q a : Fraction}
    {xs ys zs lo hi flags : List V} {A : V → Bool} {orig u v z : V}
    {π : Fraction × Fraction} {θ : Rat × Rat} {zs₀ : List (Fraction × Fraction)}
    {js : List Forest.InputJob} {ps : List Param.Job}
variable {z₀ : Packet V} {r₀ : Evaluation.Plain V} {port : Port V}
    {ports : List (Port V)} {us : List (Packet V)} {rs : List (Evaluation.Plain V)}

def items (T : Tables V) (k : Nat) (orig v : V) (p q : Fraction) (ports : List (Port V)) :=
  let n := ports.length+2
  let lab := stateLabels T.vertices orig v ports
  let ids := List.range n
  let z := many (fun i => many (fun j =>
    visit (item T k lab orig p q n i j) T.vertices) ids) ids
  (⟨z.out,z.work+32*(n+1)⟩ : Eval _)

def itemsCost (k n b : Nat) :=
  let z := visitCost n (itemCost k b)
  manyCost b (manyCost b z n) (b*n)+32*(b+1)

theorem items_spec (d : Data k T I B) (h : Holds k p R) (l : Holds k q L)
    (orig v : V) (s : ∀ x ∈ ports, x.past.length ≤ I.vertices.length) (t : ports.length+2 ≤ b) :
    let z := items T k orig v p q ports
    let y := Evaluation.plainItems I orig v R L ports
    let n := I.vertices.length
    Paired (Valid k) z.out y.out ∧ z.work ≤ itemsCost k n b ∧ y.out.length ≤ b*(b*n) := by
  let lab := labels I orig v ports
  let m := ports.length+2
  have len : (List.range m).length ≤ b := by rw [List.length_range];exact t
  have past := past_size s d.size orig v
  have rx : ∀ i j x,
      Valid k (item T k lab orig p q m i j x).out (Evaluation.makePlain I lab orig R L m i j x).out ∧
      (item T k lab orig p q m i j x).work ≤ itemCost k b := by
    intro i j x
    obtain ⟨a,c⟩ := item_spec d h l lab past orig x m i j
    exact ⟨a,Nat.le_trans c (Nat.add_le_add_left
      (Nat.mul_le_mul_left 64 (Nat.succ_le_succ (Nat.add_le_add_right t _))) _)⟩
  have f := Catalog.many_of len (fun i _ => Catalog.many_of len (fun j _ =>
    Fields.visit_of (Nat.le_refl I.vertices.length) (fun x _ => rx i j x)))
  simp only [items,d.vertices,Evaluation.plainItems,Evaluation.charged,
    Evaluation.collect_out,Meter.walk_out]
  exact ⟨f.1,Nat.add_le_add f.2.1 (Nat.mul_le_mul_left 32 (Nat.succ_le_succ t)),f.2.2⟩

def Sound (k : Nat) (us : List (Packet V)) :=
  ∀ x ∈ us, ∃ I B, Data k x.table I B

theorem sound (p : Paired (Valid k) us rs) : Sound k us := by
  induction p with
  | nil => intro v h; contradiction
  | cons e _ ih => exact List.forall_mem_cons.mpr ⟨⟨_,0,e.table⟩,ih⟩

end Plain

end Orienteering.Binary
