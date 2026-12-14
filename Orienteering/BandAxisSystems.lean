import Orienteering.BandAxisRequestMotion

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
    {rows : List (DP.Entry V)} {arcs₀ : List (DP.Arc V)} {h₀ R : Rat}

open Discount.Recovery
variable {blocks : List (Discount.Block V)} {z₀ : Zone V} {tree : Wood V} {fee₀ : V × V → Rat}
    {N₀ K₀ P₀ : Nat} {j₀ : Group V}

variable {t₀ : Trip V} {ps₀ : List (Trip V)}

variable {u₁ u₂ : Motion V} {C : Nat}

open Carve.Band.Boundary.Generate
variable {F : Type} {r₁ : Reserve.Ring V} {s₁ : Reserve.Slice V} {b₁ : Discount.Block V}
  {rs₁ : List (Reserve.Ring V)} {base : V → Bool}


/-- The number of rings is an algorithm constant. In particular
the exponent below is independent of the number of vertices. -/
def makeSystems (xs : List F) : Nat → Result (List (List F))
  | 0 => ⟨[[]],2⟩
  | n+1 =>
    let t := makeSystems xs n
    let u := productRows List.cons t.out xs
    ⟨u.out,t.work+u.work+3⟩

def systemsCost (k : Nat) : Nat → Nat
  | 0 => 2
  | n+1 => systemsCost k n+(k*(k^n*4+4)+1)+3

theorem systems_eq (xs : List F) (n : Nat) :
    (makeSystems xs n).out = Reserve.systems xs n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [makeSystems,(product_eq ..).1,ih,Reserve.systems]

theorem systems_le (xs : List F) (num : xs.length ≤ k) (n : Nat) :
    (makeSystems xs n).work ≤ systemsCost k n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have h := Nat.le_trans (Reserve.systems_bound xs n) (Nat.pow_le_pow_left num n)
    simp only [makeSystems,(product_eq ..).2,systems_eq,systemsCost]
    exact Nat.add_le_add_right (Nat.add_le_add ih (Nat.add_le_add_right (Nat.mul_le_mul num
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _)) _)) _

theorem systems_poly (n : Nat) :
    Poly fun N => systemsCost (Reserve.choices N) n := by
  induction n with
  | zero => exact constant 2
  | succ n ih =>
    have step := ((Reserve.fixed_power n).times (constant 4)).plus (constant 4)
    exact (ih.plus ((Reserve.choices_poly.times step).plus (constant 1))).plus (constant 3)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
