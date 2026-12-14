import Orienteering.BinaryFlowRound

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

def rounds (vs : List V) (F : Fees V) (k b c l m n H : Nat)
    (p : Fraction) (qs : List (V × V)) (cs : List (Price V)) :
    Nat → Eval (List (V × V))
  | 0 => ⟨[],1⟩
  | t+1 =>
    let a := step vs F k b c l m n H p qs cs
    let d := rounds vs F k b c l m n H p qs a.out.2 t
    ⟨a.out.1++d.out,a.work+d.work+4*(a.out.1.length+1)+6⟩

def roundsCost (k b c l m n H t : Nat) :=
  t*(stepCost k b c l m n H+4*(H*(n+1)+1)+6)+1

/-- The carried list is compared with the state entering round i. A new
price may use more bits temporarily, then its exact reduced value again
satisfies the common bound supplied by the entire sequence of updates. -/
theorem rounds_spec (a : Costs k b F g₀) (u : Holds l p K) (sz : I.vertices.length ≤ k)
    (len : qs.length ≤ H) {j n U : Nat}
    (lim : ∀ t ≤ U, PriceBounds m b c (pricesAt I g₀ qs n j m K ps t))
    (d : Paired (Assigned k b) cs (pricesAt I g₀ qs n j m K ps i)) (e : i+t₀ ≤ U) :
    let z := rounds I.vertices F k b c l m n H p qs cs t₀
    z.out = (Discount.Recovery.Fraction.run I g₀ qs n j m K
      (pricesAt I g₀ qs n j m K ps i) t₀).out ∧
    z.work ≤ roundsCost k b c l m n H t₀ := by
  induction t₀ generalizing i cs with
  | zero => exact ⟨rfl,by simp [rounds,roundsCost]⟩
  | succ t ih =>
    have cap := lim i (by omega)
    obtain ⟨eq,res,w,le⟩ := step_spec a u (retag d cap) cap.len sz len j n
    obtain ⟨r,y⟩ := ih (i := i+1) res (by omega)
    constructor
    · simp only [rounds,Discount.Recovery.Fraction.run]
      exact congr (congrArg List.append eq) r
    · simp only [rounds,roundsCost,Nat.succ_mul t] at y ⊢
      omega

end Flow

end Orienteering.Binary
