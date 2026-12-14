import Orienteering.LeafWood
import Orienteering.BandAscent
 
namespace Orienteering.Growth.Param.Wood.Measure
open Prune Meter
variable {V : Type} [DecidableEq V] {I : Instance V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {n k m h b j : Nat}

open Completion Poly
variable {fs : List (Frame V)} {s : State V} {H H' : Pairs V}

def stages (xs : List V) : List V → Result (List (List V × V))
  | [] => ⟨[],1⟩
  | v::vs =>
    let row := selectAll (fun w => ⟨decide (w ≠ v),2⟩) xs
    let r := stages row.out vs
    ⟨(xs,v)::r.out,row.work+6+r.work⟩

theorem stages_eq (xs vs : List V) : (stages xs vs).out = views xs vs := by
  induction vs generalizing xs with
  | nil => rfl
  | cons v vs ih => simp only [stages,select_out,ih,views]

theorem stages_le (hx : xs.length ≤ n) (vs : List V) :
    (stages xs vs).work ≤ vs.length*(spanWork n 2+6)+1 := by
  induction vs generalizing xs with
  | nil => simp [stages]
  | cons v vs ih =>
    let row := selectAll (fun w : V => ⟨decide (w ≠ v),2⟩) xs
    have cost : row.work ≤ spanWork n 2 := select_work hx (fun _ => Nat.le_refl _)
    have size : row.out.length ≤ n := by
      unfold row
      rw [select_out]
      exact Nat.le_trans (List.length_filter_le ..) hx
    specialize ih size
    change row.work+6+(stages row.out vs).work ≤ _
    rw [List.length_cons,Nat.succ_mul]
    omega

def complete (I : Instance V) (H : Pairs V) (fs : List (Frame V)) : Result (Wood V) :=
  let firstHalf := build I ⟨[],[]⟩ H
  let secondHalf := build I firstHalf.out (Growth.links fs)
  ⟨secondHalf.out.wood,firstHalf.work + secondHalf.work + 5*fs.length + 4⟩

theorem complete_eq (I : Instance V) (H : Pairs V) (fs : List (Frame V)) :
    (complete I H fs).out = finish I H fs := by
  simp only [complete,build_eq]
  rfl

def completeCost (n : Nat) := n*(addCost n+4)+1 + (n*(addCost n+4)+1) + 5*n+4

theorem complete_le (hi : I.vertices.length ≤ n) (hf : fs.length ≤ n) (hh : H.length ≤ n) :
    (complete I H fs).work ≤ completeCost n := by
  obtain ⟨size,cost⟩ := build_le I ⟨[],[]⟩ H hi (Nat.zero_le _)
  have tail := (build_le I _ (Growth.links fs) hi size).2
  have len : (Growth.links fs).length ≤ n := Nat.le_trans (List.length_filterMap_le ..) hf
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.le_trans cost (Nat.add_le_add_right (Nat.mul_le_mul_right _ hh) _))
    (Nat.le_trans tail (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) _)))
    (Nat.mul_le_mul_left _ hf)) _

structure Fits (I : Instance V) (H H' : Pairs V) (fs : List (Frame V)) (n : Nat) : Prop where
  vertices : I.vertices.length ≤ n
  frames : fs.length ≤ n
  first : H.length + fs.length ≤ n
  second : H'.length ≤ n
  blocks : (fs.length+1)*I.vertices.length ≤ n

theorem Fits.sizes (h : Fits I H H' fs n) (G : Pairs V) (s : State V) :
    Sizes I (complete I H fs).out (blockList I fs s) (rules G fs) n := by
  refine ⟨h.vertices,?_,by rw [blockList_size]; exact h.blocks,
    Nat.le_trans (List.length_filter_le ..) (Nat.le_trans (List.length_filterMap_le ..) h.frames)⟩
  rw [complete_eq]
  have a := scan_length I (Wood.empty V) H
  change (seed I H).links.length ≤ 0 + H.length at a
  have b := scan_length I (seed I H) (Growth.links fs)
  have c : (Growth.links fs).length ≤ fs.length := List.length_filterMap_le _ _
  apply Nat.le_trans b
  exact Nat.le_trans (Nat.add_le_add (by simpa using a) c) h.first

theorem complete_poly {a : Nat → Nat} (p : Poly a) : Poly (fun n => completeCost (a n)) := by
  have h := ((constant 3).times p).plus (constant 1)
  have inner := (h.plus (constant 4)).plus (constant 2)
  have add : Poly (fun n => addCost (a n)) :=
    ((h.plus h).plus (constant 6)).plus ((p.times inner).plus (constant 1))
  have u := (p.times (add.plus (constant 4))).plus (constant 1)
  exact ((u.plus u).plus ((constant 5).times p)).plus (constant 4)

end Orienteering.Growth.Param.Wood.Measure
