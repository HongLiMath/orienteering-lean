import Orienteering.BinaryPortTags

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
variable {edges : E → V × V} {Y : TablesForFlow V} {fare : V × V → Rat}
    {weight : E → Rat}
variable {ds : List (Discount.Block V)} {ts : List (Charge V)}
    {state : Discount.State V E} {x₀ : V}
variable {cfg cfg' : Config V E} {post : Discount.State V E}

def hitTwo (k n c : Nat) (edges : E → V × V) (es : List E) (xs : Values E) (z : Charge V) :=
  let a := mass k n c edges es xs z
  let v := equal ((c+1)*n+1+1) a.out (input 1 2)
  (⟨v.out,a.work+v.work+4⟩ : Eval _)

def hitCost (k n c : Nat) := massCost k n c+cost ((c+1)*n+1+1)+4

theorem hit_spec (a : Fits k n c xs es weight) (l : es.length ≤ n)
    (edges : E → V × V) (u : Matches k b z s) :
    (hitTwo k n c edges es xs z).out = decide (Discount.mass edges es weight s = 2) ∧
    (hitTwo k n c edges es xs z).work ≤ hitCost k n c := by
  obtain ⟨x,f⟩ := a.mass_spec l edges u
  have h := (x.mono (Nat.le_succ _)).eq ((Holds.of_input Size.two).mono (Nat.le_add_left ..))
  simp only [hitTwo,hitCost]
  exact ⟨Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq];exact h),
    Nat.add_le_add_right (Nat.add_le_add f (Rel.work .eq _ _ (input 1 2))) _⟩

def find (test : Charge V → Eval Bool) : List (Charge V) → Eval (Option (Charge V))
  | [] => ⟨none,1⟩
  | z::zs =>
    let a := test z
    let v := find test zs
    ⟨if a.out then some z else v.out,a.work+v.work+6⟩

def findCost (n m : Nat) := n*(m+6)+1

theorem find_spec (a : Fits k n c xs es weight) (l : es.length ≤ n)
    (edges : E → V × V) (u : Paired (Matches k b) zs bs) :
    let y := find (hitTwo k n c edges es xs) zs
    Forest.Maybe (Matches k b) y.out (bs.find? fun s => decide (Discount.mass edges es weight s = 2)) ∧
      y.work ≤ findCost bs.length (hitCost k n c) := by
  induction u with
  | nil => exact ⟨.none,by simp [find,findCost]⟩
  | @cons z s zs bs d _ ih =>
    obtain ⟨v,p⟩ := hit_spec a l edges d
    obtain ⟨e,w⟩ := ih
    simp only [find,v,List.find?_cons,List.length_cons,findCost,Nat.succ_mul bs.length]
    constructor
    · cases decide (Discount.mass edges es weight s = 2)
      · exact e
      · exact .some d
    · unfold findCost at w;omega
end Rounding

end Flow

end Orienteering.Binary
