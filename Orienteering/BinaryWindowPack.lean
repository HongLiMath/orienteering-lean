import Orienteering.BinaryWindowPick

namespace Orienteering.Binary

namespace Windows
open Bits Growth Geometry
open Discount
open Growth.Completion.Restricted.Series (Layout)
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w n m b c i j t h l f s u M D H : Nat} {V : Type}
    {I : Instance V} {T : Tables V} {β g B : Rat} {p q : Fraction}
    {A : V → V → Eval Fraction} {a : Eval Fraction}
    {xs ys vs zs : List V} {x y o : V} {par : Parameters}
    {guess : Guess V} {cs : List (List V)} {qs : List (V × V)}

def pack (A : V → V → Eval Fraction) (w : Nat) (a : Eval Fraction) (D H : Nat) :
    Nat → List V → Eval (List (List V))
  | 0, _ | _+1, [] => ⟨[],1⟩
  | n+1, x::xs =>
    let i := pick A w a x (x::xs) D H
    let z := ball A w a x (x::xs) i.out
    let y := outside A w a x (x::xs) (i.out+1)
    let t := pack A w a D H n y.out
    ⟨z.out::t.out,t.work+(i.work+z.work+y.work+8)⟩

def packCost (w c j m h l : Nat) :=
  pickCost w c j m h l+ballCost w c j m+outsideCost w c j m+8

theorem pack_spec (d : Distances I k c A) (v : Value b j a g) (l : k ≤ w)
    (t : Carve.layers D H+1+b ≤ w) (z : xs.length ≤ m) (n : Nat) :
    (pack A w a D H n xs).out = Carve.pack I g D H n xs ∧
      (pack A w a D H n xs).work ≤ 1+n*packCost w c j m D (Carve.layers D H) := by
  induction n generalizing xs with
  | zero => exact ⟨rfl,Nat.le_add_right ..⟩
  | succ n ih =>
    cases xs with
    | nil => exact ⟨rfl,Nat.le_add_right ..⟩
    | cons x xs =>
      let i := Carve.pick I g x (x::xs) D H
      have h : i ≤ Carve.layers D H := picked ..
      obtain ⟨e₁,t₁⟩ := pick_spec d v l t z x
      obtain ⟨e₂,t₂⟩ := ball_spec d v l (show i+b ≤ w by omega) z x
      obtain ⟨e₃,t₃⟩ := outside_spec d v l (show i+1+b ≤ w by omega) z x
      have sub : (Carve.outside I g x (x::xs) (i+1)).length ≤ m :=
        Nat.le_trans (List.length_filter_le ..) z
      obtain ⟨e₄,t₄⟩ := ih sub
      unfold i at e₂ e₃ e₄
      simp only [pack,Carve.pack,e₁,e₂,e₃,e₄]
      rw [Nat.succ_mul n,← Nat.add_assoc 1]
      exact ⟨trivial,Nat.add_le_add t₄
        (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add t₁ t₂) t₃) _)⟩

end Windows

end Orienteering.Binary
