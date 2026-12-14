import Orienteering.BandAxisLoadPort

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

variable {ports : List (Port V)} {offers : List (Proposal V)} {ex : List (Proposal V)}
    {qs₀ : List (Query V)} {d₀ : Draft V} {p₀ : Port V}


def install (I : Instance V) (a b : V) (ps : List (Port V))
    (os : List (Proposal V)) : Result (Program.Network V) :=
  let rows := collect (inspect I a b ps) os
  ⟨⟨ps.length+1,rows.out⟩,rows.work+ps.length+3⟩

theorem install_eq (I : Instance V) (a b : V) (ps : List (Port V))
    (os : List (Proposal V)) :
    (install I a b ps os).out = networkAt I a b ps os := by
  have aux : (collect (inspect I a b ps) os).out =
      (os.filter (admissible (labels I a b ps) (ps.length+1))).map (emitAt I a (labels I a b ps)) := by
    induction os with
    | nil => rfl
    | cons e os ih =>
      rw [collect,List.filter_cons]
      dsimp only
      rw [ih]
      unfold inspect
      dsimp only
      split <;> rfl
  simp only [install,aux,networkAt]

def installCost (N k m h : Nat) := repeated m (inspection N k h)+k+3

theorem install_le (ok : ∀ p ∈ ports, p.past.length ≤ I.vertices.length)
    (ps : ports.length ≤ k) (so : offers.length ≤ m)
    (vol : ∀ u ∈ offers, Payload.volume u ≤ h) (a b : V) :
    (install I a b ports offers).work ≤ installCost I.vertices.length k m h :=
  Nat.add_le_add_right (Nat.add_le_add
    (fits_collect so (fun e m => inspect_size ok ps (vol e m) a b)).work ps) 3

theorem install_poly {f g p u : Nat → Nat} (a : Poly f) (b : Poly g) (c : Poly p) (d : Poly u) :
    Poly fun N => installCost (f N) (g N) (p N) (u N) := by
  have left := (constant 4).times (b.plus (constant 1))
  have test := ((constant 8).times (a.plus (constant 1))).times (a.plus (constant 1))
  have scan := ((constant 16).times ((d.plus (constant 2)).plus (constant 1))).times
    (((a.plus a).plus a).plus (constant 1))
  exact ((repeated_poly c ((((left.plus left).plus test).plus scan).plus (constant 8))).plus b).plus
    (constant 3)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
