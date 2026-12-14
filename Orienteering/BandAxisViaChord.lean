import Orienteering.BandAxisCutPath
import Orienteering.BandAxisChordPorts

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

open Wood.Measure


def throughChord (I : Instance V) (x y : V) (qs es : Pairs V) :=
  let p := findChord I x y qs es
  let ds := p.out :: es
  let w := cutPath I x y ds ds.length
  let z := Recovery.tour x y (qs ++ ds ++ w.out)
  (⟨z.out,p.work+w.work+z.work+12*(qs.length+ds.length+1)⟩ : Result _)

theorem through_eq (I : Instance V) (x y : V) (qs es : Pairs V) :
    (throughChord I x y qs es).out = Gap.viaChord I x y qs es := by
  simp only [throughChord,Recovery.tour_eq,cut_eq,chord_eq,Gap.viaChord,Gap.joined]

def chordWork (n : Nat) :=
  chordRate n+((n+1)*cutStep (n+1)+3)+tourCost (n+(n+1)+(n+1))+12*(n+(n+1)+1)

theorem through_le (hi : I.vertices.length ≤ n) (len : es.length ≤ n)
    (cnt : qs.length ≤ n) (x y : V) :
    (throughChord I x y qs es).work ≤ chordWork n := by
  let ds := (findChord I x y qs es).out :: es
  have d : ds.length ≤ n+1 := Nat.succ_le_succ len
  have w := Nat.le_trans (cut_le (Nat.le_succ_of_le hi) d x y ds.length)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ d) _)
  have s : (qs ++ ds ++ (cutPath I x y ds ds.length).out).length ≤ n+(n+1)+(n+1) := by
    rw [cut_eq,List.length_append,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add cnt d)
      (Nat.le_trans (Gap.carve_size ..).length_le d)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (chord_le hi len cnt x y) w)
    (Recovery.tour_le x y s)) (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.add_le_add cnt d)))

theorem chord_work_poly {f : Nat → Nat} (p : Poly f) : Poly fun N => chordWork (f N) :=
  let q := p.plus (constant 1)
  (((chord_poly p).plus ((q.times (cut_poly q)).plus (constant 3))).plus
    (tour_poly ((p.plus q).plus q))).plus ((constant 12).times ((p.plus q).plus (constant 1)))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
