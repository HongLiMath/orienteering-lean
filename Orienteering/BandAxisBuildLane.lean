import Orienteering.BandAxisLoadSubdivision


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


variable {F : Type} {r₁ : Reserve.Ring V} {s₁ : Reserve.Slice V} {b₁ : Discount.Block V}
  {rs₁ : List (Reserve.Ring V)} {base : V → Bool}

variable {ds₁ : List F} {f₁ : F → Result Bool} {e₁ : V × V} {gap : Gap.Slot V}
    {gs : List (Gap.Slot V)} {fs : List (Frame V)} {s : State V} {ok : V × V → Bool}


open Virtual
variable {choices leftSide rightSide pool₀ bank₀ : List (List (Trip V))} {E P Z F₀ : Nat}

variable {entries : List (Request V)} {req : Request V} {steps : List (Rat × Rat)}
    {ports : List (Port V)} {draft : Draft V} {offers : List (Proposal V)}

open Calibration
variable {s₀ : Calibration.Choice} {hR : 0 < R} {mode : Mode} {pt₁ pt₂ : Node V m}


/-- Each call constructs the subdivision tables, runs all interior
queries, and projects the resulting walks for every pair of outer states.
The last factor permits the projection code to rescan coordinates and
the input keys instead of reusing the interior matrix. -/
def recoveryFactor (m N : Nat) := 64*(orderSub m N+N+m+1)

def runSub (c : Parameters) (I : Instance V) (a b : V) (m : Nat) (g ρ R : Rat)
    (nn : 0 ≤ β) : Result (Program.Network V) :=
  let J := subdivision I m
  let z := buildInner c J.out (.inl a) (.inl b) g ρ nn
  let L := Loops.labels J.out (.inl a) (.inl b) z.out.2.1
  let n := I.vertices.length
  let y := finishBoard I a b z.out.1 L z.out.2.2 (widthSub m n) R
  ⟨y.out,J.work+z.work+recoveryFactor m n*y.work+32*(n+1)⟩

def subWork (c : Parameters) (m N : Nat) :=
  refineWork m N + innerWork c (orderSub m N) +
    recoveryFactor m N * outsideCost m N (innerCap c (orderSub m N)) (widthSub m N)+32*(N+1)

theorem sub_work_poly (c : Parameters) (m : Nat) : Poly (subWork c m) := by
  have k := composed (inner_poly c) (sub_poly m)
  have p := (constant 64).times ((((sub_poly m).plus input).plus (constant m)).plus (constant 1))
  have y := p.times (finish_poly m k (width_poly m))
  exact (((refine_poly m).plus (composed (inner_work_poly c) (sub_poly m))).plus y).plus
    ((constant 32).times Poly.succ)

set_option maxHeartbeats 460000 in
theorem run_sub_spec (c : Parameters) (I : Instance V) (a b : V) (m : Nat) (g ρ R : Rat)
    (nn : 0 ≤ β) :
    let d := RouteTable.inner c I a b m g β ρ nn
    let w := RouteTable.outer I a b d (RouteTable.steps I m) R
    let y := runSub c I a b m g ρ R nn
    y.out = (w.makeBook I a b).network I a b ∧
      y.work ≤ subWork c m I.vertices.length := by
  intro d w y
  let J := subdivide I m
  have l : J.vertices.length = orderSub m I.vertices.length := all_length ..
  have u := inner_spec c J (.inl a) (.inl b) g ρ nn
  have sz := inner_size c J (.inl a) (.inl b) g ρ nn
  rw [l] at sz
  have done := finish_spec (draft := d) a b R (RouteTable.steps I m) sz
  have wk := u.2
  rw [l] at wk
  simp only [y,runSub,(subdivision_spec I m).1,← steps_eq]
  rw [u.1]
  refine ⟨done.1,Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (subdivision_spec I m).2 wk) (Nat.mul_le_mul_left _ ?_)) _⟩
  rw [← steps_eq]
  exact done.2

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
