import Orienteering.BandAxisTabulate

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

open Carve.Band.Boundary
variable {pot : V → Rat} {flag : V → Bool} {P : V → Bool}
    {X Y : Type} {grid₀ : V → Result X}


/-- Replace the distance and reward functions by completed tables.
The proof arguments disappear from evaluation. -/
def replaceData (I : Instance V) (d : V → V → Rat) (w : V → Rat)
    (hd : d = I.d) (hw : w = I.w) : Instance V :=
  { I with
    d := d
    w := w
    diag := by rw [hd]; exact I.diag
    symm := by rw [hd]; exact I.symm
    nonneg := by rw [hd]; exact I.nonneg
    triangle := by rw [hd]; exact I.triangle
    positive := by rw [hw]; exact I.positive}

omit [DecidableEq V] in
theorem replaceData_eq (I : Instance V) (d : V → V → Rat) (w : V → Rat)
    (hd : d = I.d) (hw : w = I.w) : replaceData I d w hd hw = I := by
  subst d w; rfl

def matrix (I : Instance V) (f : V → V → Result Rat) :=
  tabulate I (fun _ => (0:Rat)) (fun x => tabulate I 0 (f x))

theorem matrix_eq (I : Instance V) (f : V → V → Result Rat) :
    (matrix I f).out = fun x y => (f x y).out := by
  simp only [matrix,tabulated]

def matrixWork (N k : Nat) := tabWork N (tabWork N k)

theorem matrix_le (I : Instance V) (f : V → V → Result Rat) (h : ∀ x y, (f x y).work ≤ k) :
    (matrix I f).work ≤ matrixWork I.vertices.length k :=
  tab_le I _ _ (fun v => tab_le I _ _ (h v))

theorem matrix_poly {f g : Nat → Nat} (a : Poly f) (b : Poly g) :
    Poly fun N => matrixWork (f N) (g N) :=
  tab_poly a (tab_poly a b)

/-- The two supplied numbers price a single evaluation of the
distance and the reward, respectively. -/
def copyData (I : Instance V) (k q : Nat) : Result (Instance V) :=
  let d := matrix I (fun x y => ⟨I.d x y,k⟩)
  let w := tabulate I 0 (fun x => ⟨I.w x,q⟩)
  ⟨replaceData I d.out w.out (matrix_eq ..) (tabulated ..),d.work+w.work+4⟩

theorem copy_eq (I : Instance V) (k q : Nat) : (copyData I k q).out = I :=
  by unfold copyData; dsimp only; apply replaceData_eq

def copyWork (N k q : Nat) := matrixWork N k+tabWork N q+4

theorem copy_le (I : Instance V) (k q : Nat) :
    (copyData I k q).work ≤ copyWork I.vertices.length k q :=
  Nat.add_le_add_right (Nat.add_le_add
    (matrix_le I (fun x y => ⟨I.d x y,k⟩) (fun _ _ => Nat.le_refl _))
    (tab_le I (0:Rat) (fun x => ⟨I.w x,q⟩) (fun _ => Nat.le_refl _))) 4

theorem copy_poly {f g p : Nat → Nat} (a : Poly f) (b : Poly g) (c : Poly p) :
    Poly fun N => copyWork (f N) (g N) (p N) :=
  ((matrix_poly a b).plus (tab_poly a c)).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
