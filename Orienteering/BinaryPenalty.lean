import Orienteering.BinaryBoundFare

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

def penalty (w c m l n j i : Nat) (p : Fraction) (zs : List (Charge V)) :=
  let a := fare c l n i p
  let b := total ((w+1)*m) (fun z : Charge V => ⟨z.weight,2⟩) zs
  let d := extra ((w+1)*m) j b.out
  let z := combine (l*n+(1+c)) ((w+1)*m+j) a.out d.out
  (⟨z.out,a.work+b.work+d.work+z.work+12⟩ : Eval _)

def penaltyCost (w c m l n j : Nat) :=
  fareCost c l n+sumCost ((w+1)*m) m 2+extraCost ((w+1)*m) j+
    combineCost (l*n+(1+c)) ((w+1)*m+j)+12

omit [DecidableEq V] in
theorem penalty_spec (a : Holds c p L) (d : Paired (Matches k w) zs bs)
    (e : bs.length ≤ m) (h : i ≤ l) (n j : Nat) :
    let z := penalty w c m l n j i p zs
    Holds (limitBits n l j m w c) z.out (Zone.limit i n j L bs) ∧
    z.work ≤ penaltyCost w c m l n j := by
  obtain ⟨u,v⟩ := fare_spec a h n
  obtain ⟨s,b⟩ := sum_weights d e
  obtain ⟨q,t⟩ := extra_spec s j
  obtain ⟨g,r⟩ := combine_spec u q
  simp only [penalty,Zone.limit,limitBits,penaltyCost]
  exact ⟨g,Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add v b) t) r) _⟩

end Flow

end Orienteering.Binary
