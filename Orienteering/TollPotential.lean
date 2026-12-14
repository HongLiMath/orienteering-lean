import Orienteering.LinearTolls

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

variable {d : V × V → Rat} {K G t : Rat} {ps : Prices V} {bs : List (Block V)}
  {b : Block V} {u : Block V → Rat}


def energy (u : Block V → Rat) (ps : Prices V) :=
  total (fun p => p.1.weight * ((u p.1 - p.2)*(u p.1 - p.2))) ps

def initial (bs : List (Block V)) : Prices V := bs.map fun b => (b,0)

section
omit [DecidableEq V]

theorem energy_pos (u : Block V → Rat) (ps : Prices V) : 0 ≤ energy u ps := by
  apply total_nonneg
  intro p _
  have sq (z : Rat) : 0 ≤ z*z := by
    by_cases a : 0 ≤ z
    · exact Rat.mul_nonneg a a
    have := Rat.mul_nonneg (show 0 ≤ -z by grind) (show 0 ≤ -z by grind)
    grind
  exact Rat.mul_nonneg p.1.pos (sq _)

theorem energy_initial (bs : List (Block V)) (ok : ∀ b, 0 ≤ u b ∧ u b ≤ K) :
    energy u (initial bs) ≤ total Block.weight bs * (K*K) := by
  unfold energy initial
  induction bs with
  | nil => simp only [List.map_nil,total]; grind
  | cons b bs ih =>
    have a := (ok b).1
    have h := (ok b).2
    have := Rat.mul_nonneg b.pos (Rat.mul_nonneg (show 0 ≤ K-u b by grind)
      (show 0 ≤ K+u b by grind))
    simp only [List.map_cons,total]
    grind

theorem update_total (d : V × V → Rat) (ps : Prices V)
    (ok : ∀ b, 0 ≤ u b ∧ u b ≤ K) (steps : (es.length : Rat) + 2 ≤ G) :
    2 * testPrice d K (ps.map Prod.fst) u 1 es + energy u (update K es ps) ≤
      2 * linear d K ps es + energy u ps + total Block.weight (ps.map Prod.fst) * (G*G) := by
  unfold testPrice energy update linear
  induction ps with
  | nil => simp only [List.map_nil,total]; grind
  | cons p ps ih =>
    have t := one_update (u := u) p.1 es p.2 (ok p.1).1 (ok p.1).2 steps
    simp only [List.map_cons,total,correction,shift] at t ih ⊢
    grind

theorem initial_ok (bs : List (Block V)) (pos : 0 ≤ K) : valid K (initial bs) := by
  intro p m
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
  exact ⟨Rat.le_refl,pos⟩

theorem initial_map (bs : List (Block V)) : (initial bs).map Prod.fst = bs := by
  simp [initial,Function.comp_def]

theorem tested_zero (d : V × V → Rat) (K : Rat) (bs : List (Block V)) (u : Block V → Rat) :
    testPrice d K bs u 0 [] = 0 := by
  unfold testPrice
  induction bs with
  | nil => simp only [total]; grind
  | cons b bs ih =>
    simp only [total,correction,load] at ih ⊢
    grind
end

def width (qs : List (V × V)) (n : Nat) : Nat := qs.length * (n+1) + 2

theorem next_bound (I : Instance V) (d : V × V → Rat) (ok : valid K ps)
    (prices : ∀ b, 0 ≤ u b ∧ u b ≤ K) (r : Routes n qs ds) :
    let es := response I d qs n K ps
    let bs := ps.map Prod.fst
    let w : Rat := width qs n
    2 * testPrice d K bs u 1 es + energy u (update K es ps) ≤
      2 * K * objective d bs 1 ds + energy u ps + total Block.weight bs * (w*w) := by
  have count := (route_spec I (toll d K ps) n qs).size
  have steps : ((response I d qs n K ps).length : Rat) + 2 ≤ (width qs n : Rat) := by
    simpa only [width,Rat.natCast_add,Rat.natCast_ofNat] using
      Rat.natCast_le_natCast.mpr (Nat.add_le_add_right count 2)
  have a := update_total d ps prices steps
  have b := best_reply I d K ok r
  dsimp only
  grind

end Orienteering.Discount
