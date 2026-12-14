import Orienteering.BinaryFromBatches

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}

open Refine Growth.Completion.Restricted.Series.Loops
open Regions Regions.Search Regions.Search.Evaluation
variable {a₀ b₁ : V} {ps : List (Port V)} {w : Nat}
  {net : Program.Network V} {e : DP.Arc V} {g : DP.Graph V}


variable {i₀ : Fin m} {v₁ v₂ : Node V m}
    {xs ys : List V}
open Prune.Trim (gap)


def interpolate (T : Tables V) (k m i : Nat) (x y z : V) :=
  let w := coordinateBits k m
  let a := lookup k (x,z) T.dist
  let b := lookup k (y,z) T.dist
  let d := rsub (w+1) b.out a.out
  let f := rdiv (w+1) d.out (input (m+1) ((m+1:Nat):Rat))
  let g := rmul (w+1) (input m (i:Rat)) f.out
  let r := radd (w+1) a.out g.out
  (⟨r.out,a.work+b.work+d.work+f.work+g.work+r.work+2*unaryCost (m+1)+16⟩ : Eval _)

theorem Data.interpolate_holds (h : Data k T I B) (x y z : V) (l : i ≤ m) :
    Holds (coordinateBits k m) (Binary.interpolate T k m i x y z).out
      (interpolant I x y m i z) := by
  let w := coordinateBits k m
  have u := h.dist_holds x z
  have c := (h.dist_holds y z).sub u (by unfold w coordinateBits; omega : k+k+1 ≤ w)
  have e := Holds.of_input (Size.index (Nat.le_refl (m+1)))
  have d := c.div e (by unfold w coordinateBits; omega : k+k+1+(m+1) ≤ w)
  have f := (Holds.of_input (Size.index l)).mul d
    (by unfold w coordinateBits; omega : m+(k+k+1+(m+1)) ≤ w)
  have t : k+(m+(k+k+1+(m+1)))+1 ≤ w := by unfold w coordinateBits; omega
  simp only [Binary.interpolate,interpolant]
  exact (u.add f t).mono t

def coordinate (T : Tables V) (k : Nat) (v : Node V m) (z : V) :=
  match v with
  | .inl x => lookup k (x,z) T.dist
  | .inr (x,y,i) => Binary.interpolate T k m (i.val+1) x y z

theorem Data.coordinate_holds (h : Data k T I B) (v : Node V m) (z : V) :
    Holds (coordinateBits k m) (coordinate T k v z).out (coordOf I v z) := by
  rcases v with x|⟨x,y,i⟩
  · exact (h.dist_holds x z).mono (by unfold coordinateBits; omega)
  · simp only [coordinate,coordOf]
    exact h.interpolate_holds x y z i.isLt

end Orienteering.Binary
