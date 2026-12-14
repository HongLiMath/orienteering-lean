import Orienteering.BinaryOpenArcs

namespace Orienteering.Binary

namespace Flow
namespace Rounding
open Bits
variable {k b c j l n m t w h i r : Nat} {V E W : Type}
    [DecidableEq V] [DecidableEq E] [DecidableEq W]
    {I : Instance V} {T : Tables V} {B x y : Rat} {p q : Fraction}
    {es us : List E} {a e : E} {ends : E → W × W} {d f g : E → Rat}
    {v : W} {bs : List (Discount.Block V)} {zs : List (Charge V)}
    {z : Charge V} {s : Discount.Block V}
variable {xs ys : Values E} {read : E → Eval Fraction}

def maskValue (k n b : Nat) (xs ys : Values E) (e : E) :=
  let t := openBit k n b xs e
  let y := fetch k n ys e
  (⟨if t.out then y.out else zero,t.work+y.work+4⟩ : Eval _)

def maskCost (k n b : Nat) := openCost k n b+fetchCost k n+4

theorem Fits.mask_spec (a : Fits k n b xs es f) (r : Encodes k n ys d)
    (s : ys.length ≤ n) (sc : ∀ e, Scale 1 (n*n) (d e)) (t : e ∈ es) :
    Holds (n*n) (maskValue k n b xs ys e).out (if Discount.openArc f e then d e else 0) ∧
    (maskValue k n b xs ys e).work ≤ maskCost k n b := by
  obtain ⟨z,c⟩ := a.open_spec t
  simp only [maskValue,z]
  constructor
  · split
    · exact ⟨r.atKey e,(sc e).size (by decide) (one_le_pow _)⟩
    · exact Holds.zero _
  · exact Nat.add_le_add_right (Nat.add_le_add c (fetch_work k s e)) _

def direction (k n b h : Nat) (ends : E → W × W) (es : List E) (xs : Values E) :=
  let z := select (openBit k n b xs) es
  let r := cycle k n h ends z.out
  match r.out with
  | none => (⟨none,z.work+r.work+4⟩ : Eval _)
  | some ys =>
    let d := visit (keyed (maskValue k n b xs ys)) es
    ⟨some d.out,z.work+r.work+d.work+8⟩

def directionCost (k n b h : Nat) :=
  selectCost n (openCost k n b)+cycleCost k n h n+visitCost n (maskCost k n b+2)+8


theorem Fits.direction_spec (a : Fits k n b xs es f) (l : es.length ≤ n) (h : Nat) (ends : E → W × W) :
    let r := direction k n b h ends es xs
    Forest.Maybe (fun ys d => Fits k n (n*n) ys es d) r.out (Discount.direction ends es f) ∧
    r.work ≤ directionCost k n b h := by
  obtain ⟨p,u⟩ := select_spec (test:=openBit k n b xs) (P:=Discount.openArc f) l (fun _ t=> a.open_spec t)
  have le := Nat.le_trans (List.length_filter_le (Discount.openArc f) es) l
  obtain ⟨r,c⟩ := cycle_spec k n h ends le
  have w : (cycle k n h ends (es.filter (Discount.openArc f))).work ≤ cycleCost k n h n :=
    Nat.le_trans c (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _)
  simp only [direction,Discount.direction,p]
  cases t : Discount.cycle ends (es.filter (Discount.openArc f)) with
  | none =>
    rw [t] at r
    simp only [r.empty,Option.map_none]
    exact ⟨.none,by unfold directionCost;omega⟩
  | some d =>
    rw [t] at r
    obtain ⟨ys,eq,v,len⟩:= r.value
    have sc (e:E) := (cycle_bound t e).mono (Nat.mul_le_mul le le)
    obtain ⟨m,cost⟩:=materialize (f:=fun e=>if Discount.openArc f e then d e else 0)
      (read:=maskValue k n b xs ys) l (fun _ z=>a.mask_spec v (Nat.le_trans len le) sc z) k
    simp only [eq,Option.map_some]
    exact ⟨.some m,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add u w) cost) 8⟩
end Rounding

end Flow

end Orienteering.Binary
