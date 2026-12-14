import Orienteering.BinarySolvePath

namespace Orienteering.Binary

namespace Flow
open Bits Growth
open Discount (Block Zone)
open Forest (AtPeriod Period Journal DescribesRun Flags)
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k m n b c j l i w H : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y L lam : Rat} {p q r : Fraction}
    {a u v : V} {flags vs : List V} {A : V → Bool} {Z : Zone V}
    {es qs us : List (V × V)} {e : V × V}
    {f : Period V} {g : Frame V} {fs : List (Period V)} {gs : List (Frame V)}
    {bs : List (Block V)} {s : Block V}
variable {z : Charge V} {zs : List (Charge V)} {record : Journal V}
variable {R : ZoneTable V}
variable {F : Fees V} {g₀ : V × V → Rat}
variable {Y : TablesForFlow V} {N : Nat}
variable {K : Rat} {ps : Discount.Prices V} {st : Block V × Rat}
variable {cs ds : List (Price V)} {pr : Price V}
open Discount (iterations ceilingRate)
variable {t₀ i₀ : Nat}

def batch (vs : List V) (F : Fees V) (k b c l m n : Nat) (p : Fraction) (cs : List (Price V))
    (qs : List (V × V)) :=
  send k (tollBits m b c l) n (quote F k b c l m p cs) vs qs

def batchCost (k b c l m n H : Nat) :=
  sendCost k (tollBits m b c l) (quoteCost k b c l m) n H

theorem batch_spec (a : Costs k b F g₀) (u : Holds l p K) (d : Paired (Tagged k b c) cs ps)
    (h : ps.length ≤ m) (sz : I.vertices.length ≤ k) (len : qs.length ≤ H) (j n : Nat) :
    let z := batch I.vertices F k b c l m n p cs qs
    z.out = (Discount.Recovery.Fraction.batch I g₀ qs n j m K ps).out ∧
    z.work ≤ batchCost k b c l m n H ∧ z.out.length ≤ H*(n+1) := by
  rw [Discount.Recovery.Fraction.batch_eq]
  exact send_spec sz (quote_spec a u d h) len n

def step (vs : List V) (F : Fees V) (k b c l m n H : Nat)
    (p : Fraction) (qs : List (V × V)) (cs : List (Price V)) :=
  let a := batch vs F k b c l m n p cs qs
  let d := renew k c l (H*(n+1)) p a.out cs
  (⟨(a.out,d.out),a.work+d.work+6⟩ : Eval _)

def stepCost (k b c l m n H : Nat) :=
  batchCost k b c l m n H+renewCost k c l (H*(n+1)) m+6

theorem step_spec (a : Costs k b F g₀) (u : Holds l p K) (d : Paired (Tagged k b c) cs ps)
    (h : ps.length ≤ m) (sz : I.vertices.length ≤ k) (len : qs.length ≤ H) (j n : Nat) :
    let z := step I.vertices F k b c l m n H p qs cs
    let r := (Discount.Recovery.Fraction.batch I g₀ qs n j m K ps).out
    z.out.1 = r ∧ Paired (Assigned k b) z.out.2
      (Discount.Recovery.Fraction.renew K j r ps).out ∧
    z.work ≤ stepCost k b c l m n H ∧ z.out.1.length ≤ H*(n+1) := by
  obtain ⟨eq,v,le⟩ := batch_spec a u d h sz len j n
  obtain ⟨r,t⟩ := renew_spec u le d h j
  rw [← eq]
  exact ⟨rfl,r,Nat.add_le_add_right (Nat.add_le_add v t) _,le⟩

end Flow

end Orienteering.Binary
