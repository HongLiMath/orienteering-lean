import Orienteering.BandAxisComputeMetric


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


open Carve.Band.Boundary.Generate

def makeNodes (I : Instance V) (m : Nat) : Result (List (Node V m)) :=
  let z := List.finRange m
  let q := productRows Prod.mk z I.vertices
  let r := productRows Prod.mk q.out I.vertices
  let p := prepend (@Sum.inr V _) [] r.out
  let u := prepend Sum.inl p.out I.vertices
  ⟨u.out,8*(m+1)+q.work+r.work+p.work+u.work+6⟩

def nodeWork (m N : Nat) :=
  8*(m+1)+(N*(m*4+4)+1)+(N*((N*m)*4+4)+1)+(N*(N*m)*4+1)+(N*4+1)+6

omit [DecidableEq V] in
theorem node_spec (I : Instance V) (m : Nat) :
    (makeNodes I m).out = (subdivide I m).vertices ∧
    (makeNodes I m).work = nodeWork m I.vertices.length := by
  change _ = Refine.all I m ∧ _
  simp only [makeNodes, (product_eq ..).1,(product_eq ..).2,(prepend_eq ..).1,
    (prepend_eq ..).2,List.append_nil,List.length_finRange]
  have hp := Refine.pairs_size I.vertices (List.finRange m)
  have hq := Refine.pairs_size I.vertices (pairsOf I.vertices (List.finRange m))
  simp only [pairsOf,List.length_finRange] at hp hq
  simp only [hp,hq,Refine.all,pairsOf,nodeWork,and_self]

theorem node_poly (m : Nat) : Poly (nodeWork m) := by
  let rows := input.times (constant m)
  have p := (input.times (constant (m*4+4))).plus (constant 1)
  have q := (input.times ((rows.times (constant 4)).plus (constant 4))).plus (constant 1)
  have r := ((input.times rows).times (constant 4)).plus (constant 1)
  exact (((((constant (8*(m+1))).plus p).plus q).plus r).plus
    ((input.times (constant 4)).plus (constant 1))).plus (constant 6)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
