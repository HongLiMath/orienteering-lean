import Orienteering.TollPotential

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

variable {d : V × V → Rat} {K G t : Rat} {ps : Prices V} {bs : List (Block V)}
  {b : Block V} {u : Block V → Rat}


/-- The concatenated arc occurrences have a common denominator, the
number of rounds. Paths in different rounds need not coincide. -/
def rounds (I : Instance V) (d : V × V → Rat) (qs : List (V × V)) (n : Nat) (K : Rat)
    (ps : Prices V) : Nat → List (V × V)
  | 0 => []
  | m+1 =>
    let head := response I d qs n K ps
    head ++ rounds I d qs n K (update K head ps) m

theorem rounds_size (I : Instance V) (d : V × V → Rat) (qs : List (V × V))
    (n : Nat) (K : Rat) (ps : Prices V) (m : Nat) :
    (rounds I d qs n K ps m).length ≤ m * (qs.length * (n+1)) := by
  induction m generalizing ps with
  | zero => simp [rounds]
  | succ m ih =>
    rw [rounds,List.length_append,Nat.succ_mul,Nat.add_comm _ (qs.length * (n+1))]
    exact Nat.add_le_add (route_spec I (toll d K ps) n qs).size (ih _)

theorem rounds_balance (I : Instance V) (d : V × V → Rat) (qs : List (V × V))
    (n : Nat) (K : Rat) (ps : Prices V) (m : Nat) (v : V) :
    total (divergence v) (rounds I d qs n K ps m) =
      (m : Rat) * total (divergence v) qs := by
  induction m generalizing ps with
  | zero => simp [rounds,total,Rat.zero_mul]
  | succ m ih =>
    rw [rounds,total_append,ih,response,(route_spec ..).net,Rat.natCast_add]
    grind

theorem rounds_cost (I : Instance V) (d : V × V → Rat) (m : Nat) (pos : 0 ≤ K)
    (ok : valid K ps) (prices : ∀ b, 0 ≤ u b ∧ u b ≤ K) (r : Routes n qs ds) :
    let bs := ps.map Prod.fst
    let w : Rat := width qs n
    2 * testPrice d K bs u m (rounds I d qs n K ps m) ≤
      (m : Rat) * (2*K*objective d bs 1 ds + total Block.weight bs * (w*w)) + energy u ps := by
  induction m generalizing ps with
  | zero =>
    dsimp only [rounds]
    rw [show ((0 : Nat) : Rat) = 0 from rfl,tested_zero]
    have := energy_pos u ps
    grind
  | succ m ih =>
    have next := next_bound I d ok prices r
    specialize ih (update_valid pos ps (response I d qs n K ps))
    dsimp only at ih next ⊢
    rw [weights_unchanged] at ih
    rw [rounds,Rat.natCast_add,Rat.add_comm (m : Rat),test_add]
    grind

theorem average_bound (I : Instance V) (d : V × V → Rat) (bs : List (Block V))
    (m : Nat) (pos : 0 ≤ K) (r : Routes n qs ds) :
    let es := rounds I d qs n K (initial bs) m
    let w : Rat := width qs n
    2 * K * objective d bs m es ≤ 2 * K * m * objective d bs 1 ds +
      total Block.weight bs * (K*K + m*(w*w)) := by
  let es := rounds I d qs n K (initial bs) m
  have v := witness_ok pos m es
  have p := rounds_cost I d m pos (initial_ok bs pos) v r
  have e := energy_initial bs v
  dsimp only [es] at p ⊢
  rw [initial_map,tested] at p
  grind

end Orienteering.Discount
