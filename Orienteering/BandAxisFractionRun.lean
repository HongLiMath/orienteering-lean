import Orienteering.BandAxisPriceProof

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Evaluation
open Poly
variable {A : V → Bool} {l r lam : Rat} {p q k h : Nat} {ps : List (Part V)}
  {ts us rs : List (Trip V)} {w : Guess V} {c : Parameters} {cfg : Scheme V}
  {b : Completion.Plan V} {e : DP.Arc V} {ms ns : Moves V}

variable {sol alt : Group V → List (Trip V)} {rng : Group V → V}
  {jobs : List (Group V)} {Q J T : Nat} {xs ys : List V}

variable {a₀ b₀ : V} {L : DP.Labels V} {nn : 0 ≤ β}
  {i j N : Nat} {u : Query V} {v₀ : Proposal V} {book : Book V}

open Growth.Meter
variable {G : DP.Graph V} {net : Program.Network V} {row₀ : DP.Entry V}
    {rows : List (DP.Entry V)} {arcs : List (DP.Arc V)} {h₀ R : Rat}

open Discount.Recovery
variable {blocks : List (Discount.Block V)} {z₀ : Zone V} {tree : Wood V} {fee₀ : V × V → Rat}
    {N₀ K₀ P₀ : Nat} {j₀ : Group V}


/-- The two networks use different path lengths in the fractional
solver. Keep its bound n explicit, even when n exceeds the order
of the metric. -/
def fractionalRun (I : Instance V) (d : V × V → Rat) (j m : Nat)
    (bs : List (Discount.Block V)) (qs : Pairs V) (n p : Nat) :=
  let t := Fraction.run I d qs n j m (ceilingRate qs n p) (Discount.initial bs)
    (iterations qs n p)
  Result.mk t.out (t.work+5*bs.length+qs.length+n+20)

theorem fractional_eq (I : Instance V) (d : V × V → Rat) (j m : Nat)
    (bs : List (Discount.Block V)) (qs : Pairs V) (n p : Nat) :
    (fractionalRun I d j m bs qs n p).out = fractional I d bs qs n p :=
  Fraction.run_eq ..

def responseSize (n k p : Nat) := Fraction.count n k p * (k*(n+1))

theorem fraction_spec (I : Instance V) (d : V × V → Rat) (j p : Nat)
    (hi : I.vertices.length ≤ n) (len : qs.length ≤ k) (sz : blocks.length ≤ m) :
    (fractionalRun I d j m blocks qs n p).work ≤ Fraction.budget n j m k p ∧
    (fractionalRun I d j m blocks qs n p).out.length ≤ responseSize n k p := by
  have w := Nat.add_le_add_right (Nat.mul_le_mul_right (n+1) len) 2
  have it : iterations qs n p ≤ Fraction.count n k p :=
    Nat.mul_le_mul_left p (Nat.mul_le_mul_left p (Nat.mul_le_mul w w))
  have cap : (Discount.initial blocks).length ≤ m := by
    rw [Discount.initial,List.length_map]; exact sz
  have r := Fraction.run_le d (ceilingRate qs n p) j hi len cap (iterations qs n p)
  have h := Nat.le_trans r (Nat.add_le_add_right (Nat.mul_le_mul_right _ it) _)
  constructor
  · exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add h (Nat.mul_le_mul_left _ sz)) len) _) _
  rw [fractional_eq,fractional]
  exact Nat.le_trans (rounds_size ..) (Nat.mul_le_mul it (Nat.mul_le_mul_right _ len))

open Discount.Recovery.Fraction

theorem response_poly {f g h : Nat → Nat} (a : Poly f) (b : Poly g) (c : Poly h) :
    Poly fun N => responseSize (f N) (g N) (h N) :=
  let w := b.times (a.plus (constant 1))
  let s := w.plus (constant 2)
  (c.times (c.times (s.times s))).times w

theorem fraction_poly {a b f g h : Nat → Nat} (q : Poly a) (s : Poly b)
    (v : Poly f) (r : Poly g) (nn : Poly h) :
    Poly (fun n => Fraction.budget (h n) (a n) (b n) (f n) (g n)) := by
  have w := v.times (nn.plus (constant 1))
  have step := w.plus (constant 2)
  have it := r.times (r.times (step.times step))
  have t := (constant 2).times q
  have arc := (q.plus (constant 4)).plus (s.times (t.plus (constant 12)))
  have price := (s.times (((w.times (t.plus (constant 7))).plus (constant 1)).plus
    (constant 11))).plus (constant 1)
  have cost := (((send_poly nn v arc).plus price).plus ((constant 2).times w)).plus (constant 8)
  exact (((((it.times cost).plus (constant 1)).plus ((constant 5).times s)).plus v).plus nn).plus
    (constant 20)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
