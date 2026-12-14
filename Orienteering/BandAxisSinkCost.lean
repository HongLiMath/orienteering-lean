import Orienteering.BandAxisCompile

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


theorem columns_poly {f : Nat → Nat} (a : Poly f) :
    Poly fun N => Program.columns (f N) :=
  ((constant 256).times a).times a

theorem compile_poly {f g : Nat → Nat} (a : Poly f) (b : Poly g) :
    Poly fun N => compileCost (f N) (g N) := by
  have p := (constant 1).plus (b.times ((constant 13).plus
    ((constant 6).times (columns_poly a))))
  have two := (constant 2).times a
  have q := (constant 1).plus (two.times
    (((constant 2).times (two.times b)).plus (constant 4)))
  exact (p.plus q).plus (constant 12)

theorem row_poly {f g : Nat → Nat} (a : Poly f) (b : Poly g) :
    Poly fun N => rowWork (f N) (g N) := by
  have p := ((a.times (b.plus (constant 14))).plus ((constant 6).times a)).plus (constant 5)
  have q := (constant 1).plus (a.times ((constant 5).plus ((a.plus a).times (constant 8))))
  exact ((p.plus q).plus ((constant 12).times a)).plus (constant 12)

theorem table_poly {f g u v : Nat → Nat} (a : Poly f) (b : Poly g) (x : Poly u) (y : Poly v) :
    Poly fun N => tableWork (f N) (g N) (u N) (v N) := by
  have p := (constant 1).plus (x.times (row_poly a b))
  have q := (constant 1).plus (y.times ((constant 5).plus (a.times (constant 8))))
  exact ((p.plus q).plus ((constant 10).times y)).plus (constant 6)

def tableCost (k n : Nat) :=
  compileCost n k + tableWork ((k+1)*(Program.columns n+1)) (pathSize k n) (2*n*k)
    (Program.columns n+1)

def compiledSink (net : Program.Network V) (n : Nat) (R : Rat) :=
  let a := compile net n R
  let b := sink a.out
  (⟨b.out,a.work+b.work⟩ : Result _)

omit [DecidableEq V] in
theorem compiled_eq (net : Program.Network V) (n : Nat) (R : Rat) :
    (compiledSink net n R).out = DP.sinkRows (Program.compile net n R) := by
  simp only [compiledSink,compile_eq,sink_eq]

omit [DecidableEq V] in
theorem compiled_le (h : FitsSize net k) (n : Nat) (R : Rat) :
    (compiledSink net n R).work ≤ tableCost k n := by
  simp only [compiledSink,compile_eq,tableCost]
  exact Nat.add_le_add (compile_le h.arcs _ _) (sink_le
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ h.sink)) (h.schedule n R)
    (Nat.le_trans (Program.schedule_size ..) (Nat.mul_le_mul_left _ h.arcs)) (Nat.le_refl _))

theorem compiled_poly {f g : Nat → Nat} (a : Poly f) (b : Poly g) :
    Poly fun N => tableCost (f N) (g N) := by
  have cols := (columns_poly b).plus (constant 1)
  exact (compile_poly b a).plus (table_poly ((a.plus (constant 1)).times cols)
    (path_poly a b) (((constant 2).times b).times a) cols)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
