import Orienteering.BinaryValuesMap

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

def bit (x v : W) : Fraction := if x = v then input 0 1 else zero

theorem bit_spec (x v : W) : Holds 0 (bit x v) (if x = v then 1 else 0) := by
  unfold bit
  split
  · exact Holds.of_input (Size.one 0)
  · exact Holds.zero 0

def divergence (k : Nat) (v : W) (u : W × W) :=
  let p := rsub 2 (bit u.1 v) (bit u.2 v)
  (⟨p.out,p.work+8*(k+1)+6⟩ : Eval _)

def divergenceCost (k : Nat) := (addCost 2+2)+8*(k+1)+6

theorem divergence_spec (k : Nat) (v : W) (u : W × W) :
    Holds 1 (divergence k v u).out (Discount.divergence v u) ∧
    (divergence k v u).work ≤ divergenceCost k := by
  simp only [divergence,Discount.divergence,divergenceCost]
  exact ⟨(bit_spec u.1 v).sub (bit_spec u.2 v) (Nat.le_refl _),
    Nat.add_le_add_right (Nat.add_le_add_right (rsub_work ..) _) _⟩

def flux (k n h : Nat) (ends : E → W × W) (v : W) (xs : Values E) (e : E) :=
  let a := fetch k n xs e
  let d := divergence k v (ends e)
  let u := rmul (n*n+1+1) a.out d.out
  (⟨u.out,a.work+d.work+u.work+h+8⟩ : Eval _)

def fluxCost (k n h : Nat) := fetchCost k n+divergenceCost k+mulCost (n*n+1+1)+h+8

theorem flux_spec (a : Encodes k n xs d) (l : xs.length ≤ n)
    (z : ∀ e, Scale 1 (n*n) (d e)) (h : Nat) (ends : E → W × W) (v : W) (e : E) :
    Holds (n*n+1) (flux k n h ends v xs e).out (d e*Discount.divergence v (ends e)) ∧
    (flux k n h ends v xs e).work ≤ fluxCost k n h := by
  have u : Holds (n*n) (fetch k n xs e).out (d e) :=
    ⟨a.atKey e,(z e).size (by decide) (one_le_pow _)⟩
  obtain ⟨y,b⟩ := divergence_spec k v (ends e)
  simp only [flux,fluxCost]
  exact ⟨u.mul y (Nat.le_refl _), Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (fetch_work k l e) b) (rmul_work ..)) _) _⟩

def net (k n h : Nat) (ends : E → W × W) (v : W) (xs : Values E) (es : List E) :=
  total ((n*n+1+1)*n) (flux k n h ends v xs) es

def netCost (k n h : Nat) := sumCost ((n*n+1+1)*n) n (fluxCost k n h)

theorem net_spec (a : Encodes k n xs d) (l : xs.length ≤ n)
    (z : ∀ e, Scale 1 (n*n) (d e)) (m : es.length ≤ n)
    (h : Nat) (ends : E → W × W) (v : W) :
    Represents (net k n h ends v xs es).out (Discount.net ends es d v) ∧
    (net k n h ends v xs es).work ≤ netCost k n h := by
  obtain ⟨u,w⟩ := fixed_sum (flux_spec a l z h ends v) m
  exact ⟨u.rep,w⟩

end Rounding

end Flow

end Orienteering.Binary
