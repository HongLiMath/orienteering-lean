import Orienteering.BinaryGapPrice

namespace Orienteering.Binary

namespace Mixing
open Bits Growth Flow
open Forest (Period Journal AtPeriod DescribesRun)
open Growth.Param (Wood)
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k m n b c j l i w h t N : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B L x η : Rat} {p q : Fraction}
    {f g : Journal V} {a d : Growth.Record V} {fs : List (Period V)} {gs : List (Frame V)}
    {u : Period V} {v : Frame V} {plan : Completion.Plan V}
    {es : List (V × V)} {flags : List V} {A : V → Bool}
    {π : Fraction × Fraction} {θ : Rat × Rat}
variable {tree nextTree : Wood V} {rules levels : List (V → Bool)}
    {xs ys : List V} {x₀ y₀ : V}
variable {edge t₀ : V × V} {allowed : V × V → Bool}

def expand (T : Tables V) (k n j i : Nat) (allowed : V × V → Bool) (es : List (V × V)) :=
  many (detour T k n j i allowed) es

def expandCost (k n j : Nat) := manyCost n (solveCost k (k+1) (tollCost k j) n) (n+1)

theorem expand_spec (a : Data k T I B) (r : i ≤ n) (len : es.length ≤ n) (j : Nat)
    (allowed : V × V → Bool) :
    let z := expand T k n j i allowed es
    z.out = (Discount.Recovery.expand I allowed j i es).out ∧ z.work ≤ expandCost k n j := by
  refine ⟨?_,(many_bound (f:=detour T k n j i allowed) len
    (fun e _=>(detour_spec a r j allowed e).2)).1⟩
  simp only [expand,many_out,Discount.Recovery.expand_eq,Discount.Gap.expand,
    (detour_spec a r j allowed _).1]

def patched (I : Instance V) (T : Tables V) (k n j : Nat) (plan : Completion.Plan V)
    (es : List (V × V)) :=
  let z := expand T k n j plan.n plan.allowed es
  let c := Evaluation.fixSlots I z.out plan.gaps
  let t := Discount.Recovery.tour plan.x plan.y (plan.H ++ es ++ c.out)
  (⟨t.out,z.work+Movement.scale k*(c.work+t.work+12*(plan.H.length+es.length+1))⟩ : Eval _)

def patchedCost (k n j : Nat) := expandCost k n j + Movement.scale k*Evaluation.patchCost n j

theorem patched_spec (u : Data k T I B) (hi : I.vertices.length ≤ n)
    (len : es.length ≤ n) (s : Evaluation.PlanSize plan n) (j : Nat) :
    let y := patched I T k n j plan es
    y.out = (Evaluation.patched I plan j es).out ∧ y.work ≤ patchedCost k n j ∧
      y.out.length ≤ 2*Evaluation.tourRoom n := by
  obtain ⟨e,t⟩ := expand_spec u s.rounds len j plan.allowed
  obtain ⟨v,g⟩ := Evaluation.patched_le hi len s j
  simp only [patched,patchedCost,e,Evaluation.patched] at v g ⊢
  refine ⟨trivial,Nat.add_le_add t (Nat.mul_le_mul_left _ (Nat.le_trans ?_ v)),g⟩
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_left ..) _) _
end Mixing

end Orienteering.Binary
