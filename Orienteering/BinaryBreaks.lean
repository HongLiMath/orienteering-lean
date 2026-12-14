import Orienteering.BinaryMoments

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y hi limit η : Rat} {p q r : Fraction}
    {a u v : V} {flags vs : List V} {A : V → Bool}
    {xs ys : List Rat} {rs ss : List Fraction}

def ratio (k : Nat) (p q : Fraction) := rdiv (k+k+k+1) q p

theorem ratio_spec (v : Holds k p x) (t : Holds (k+k) q y) :
    Holds (gridWidth k) (ratio k p q).out (y/x) ∧
    (ratio k p q).work ≤ cost (k+k+k+1) :=
  ⟨(t.div v (Nat.le_refl _)).mono (Nat.le_add_right ..),Op.work .div _ q p⟩

def breaksAt (T : Tables V) (k : Nat) (rs : List Fraction) (v : V) :=
  let w := lookup k v T.prize
  let b := less (k+1) zero w.out
  if b.out then
    let z := visit (ratio k w.out) rs
    (⟨z.out,w.work+b.work+z.work+8⟩ : Eval _)
  else ⟨[],w.work+b.work+6⟩

def breaksAtCost (k : Nat) :=
  readCost k+lessCost (k+1)+visitCost (k+1) (cost (k+k+k+1))+8

def breakRow (I : Instance V) (ts : List Rat) (v : V) :=
  if 0 < I.w v then ts.map (fun t => t / I.w v) else []

theorem breaks_at (h : Data k T I B) (a : Paired (Holds (k+k)) rs xs)
    (l : xs.length ≤ k+1) (v : V) :
    Paired (Holds (gridWidth k)) (breaksAt T k rs v).out (breakRow I xs v) ∧
    (breaksAt T k rs v).work ≤ breaksAtCost k ∧ (breakRow I xs v).length ≤ k+1 := by
  obtain ⟨d,c⟩ := read_weight h v
  simp only [breaksAt,breakRow,(Holds.zero k).lt d,less_work]
  split
  · have sp := visit_spec (f := ratio k (lookup k v T.prize).out) (g := fun t => t / I.w v)
      a (fun _ _ x => ratio_spec d x) l
    exact ⟨sp.1,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right c _) sp.2) _,
      Nat.le_trans (Nat.le_of_eq (List.length_map ..)) l⟩
  · exact ⟨.nil,by simp only [breaksAtCost]; omega,Nat.zero_le _⟩

theorem breaks_spec (h : Data k T I B)
    (a : Paired (Holds (k+k)) rs (Param.moments η m)) (e : m ≤ k) :
    Paired (Holds (gridWidth k)) (many (breaksAt T k rs) T.vertices).out (Growth.breaks I η m) ∧
    (many (breaksAt T k rs) T.vertices).work ≤ manyCost k (breaksAtCost k) (k+1) := by
  obtain ⟨z,c,_⟩ := many_spec (xs := I.vertices)
    (fun v _ => breaks_at h a (moments_len η e) v)
  have eq : I.vertices.flatMap (breakRow I (Param.moments η m)) = Growth.breaks I η m := by
    unfold Growth.breaks
    apply congrArg (fun f : V → List Rat => I.vertices.flatMap f)
    funext v
    simp only [Param.moments,breakRow,List.map_map,Function.comp_def]
  rw [eq] at z
  rw [h.vertices]
  exact ⟨z,Nat.le_trans c (Nat.add_le_add_right (Nat.mul_le_mul_right _ h.size) 1)⟩

end Forest

end Orienteering.Binary
