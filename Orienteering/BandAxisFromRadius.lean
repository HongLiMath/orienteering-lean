import Orienteering.BandAxisForwardBuild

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

abbrev Source (V : Type) := V → V → Rat → Result (Program.Network V)
variable {src : Source V} {s : Calibration.Choice}


def counted (m k : Nat) := m*(k+2)+1

theorem mapped {X Y : Type} {f : X → Result Y} {xs : List X} (num : xs.length ≤ m)
    (bound : ∀ x ∈ xs, (f x).work ≤ k) : Fits (Meter.walk f xs) (counted m k) := by
  refine ⟨Nat.le_trans (Meter.walk_work _ _ bound) (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ num) _),?_⟩
  rw [walk_out,List.length_map,counted]
  have more := Nat.mul_le_mul_left m (show 1 ≤ k+2 by omega)
  omega

theorem counted_poly {f g : Nat → Nat} (a : Poly f) (b : Poly g) :
    Poly (fun N => counted (f N) (g N)) :=
  (a.times (b.plus (constant 2))).plus (constant 1)

def perRadius (net : Result (Program.Network V)) (n : Nat) (hs : List Rat) :=
  let rows := Meter.walk (compile net.out n) hs
  (⟨rows.out,net.work+rows.work+3⟩ : Result _)

def radiusCost (N k q : Nat) :=
  q+counted (N*N) (compileCost (N+1) k)+3

omit [DecidableEq V] in
theorem radius_eq (p : Result (Program.Network V)) (n : Nat) (hs : List Rat) :
    (perRadius p n hs).out = hs.map (Program.compile p.out n) := by
  simp only [perRadius,walk_out,compile_eq]

omit [DecidableEq V] in
theorem radius_le (p : Result (Program.Network V)) (work : p.work ≤ q)
    (arcs : p.out.arcs.length ≤ k) (I : Instance V) (a : V) :
    Fits (perRadius p (Grid.size I) (Grid.guesses I a)) (radiusCost I.vertices.length k q) := by
  have f := mapped (Grid.guess_count I a) (fun h _ => compile_le arcs (Grid.size I) h)
  exact ⟨Nat.add_le_add_right (Nat.add_le_add work f.work) _,
    Nat.le_trans f.size (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_right ..))⟩

theorem radius_poly {f g : Nat → Nat} (a : Poly f) (b : Poly g) :
    Poly fun N => radiusCost N (f N) (g N) :=
  (b.plus (counted_poly Poly.square (compile_poly Poly.succ a))).plus (constant 3)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
