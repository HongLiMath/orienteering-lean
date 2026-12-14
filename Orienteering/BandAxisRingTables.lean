import Orienteering.BandAxisRingPieces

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


def rings (I : Instance V) (A : V → Bool) (l g : Rat) (base : V → Bool) (n j : Nat) :=
  let u := slices I A l g base j
  let v := triples Reserve.Ring.mk I.vertices u.out u.out
  let w := makeSystems v.out n
  (⟨w.out,u.work+v.work+w.work+6⟩ : Result _)

theorem rings_eq (I : Instance V) (A : V → Bool) (l g : Rat) (base : V → Bool) (n j : Nat) :
    (rings I A l g base n j).out = Reserve.menu I A l g base n := by
  simp only [rings,systems_eq,(triples_eq ..).1,slices_eq,Reserve.menu,Reserve.linksFor]

def ringsRate (N j n : Nat) :=
  sliceListWork N j+tripleCost N (frameRoom N) (frameRoom N)+systemsCost (Reserve.choices N) n+6

theorem rings_le (I : Instance V) (A : V → Bool) (pos : 0 ≤ l) (g : Rat)
    (base : V → Bool) (n j : Nat) :
    (rings I A l g base n j).work ≤ ringsRate I.vertices.length j n := by
  have h := Reserve.catalog_length I A pos g base
  have le := Nat.le_trans (Reserve.links_count I.vertices (Reserve.catalog I A l g base))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul h h))
  let cs := Reserve.catalog I A l g base
  have count : (triples Reserve.Ring.mk I.vertices cs cs).out.length ≤ Reserve.choices I.vertices.length := by
    rw [(triples_eq ..).1]
    exact le
  simp only [rings,slices_eq]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (slices_le I A pos g base j)
    (triple_le Reserve.Ring.mk (Nat.le_refl I.vertices.length) h h))
    (systems_le _ count n)) _

theorem rings_poly {f : Nat → Nat} (h : Poly f) (n : Nat) :
    Poly fun N => ringsRate N (f N) n :=
  (((slice_list_poly h).plus (triple_poly input frame_poly_bound frame_poly_bound)).plus
    (systems_poly n)).plus (constant 6)

def makeTrip (z : Reserve.Ring V) :=
  let q := Window.closedTrip z
  (⟨q,12*(q.arcs.length+1)⟩ : Result _)

def closeRings (I : Instance V) (A : V → Bool) (l g : Rat) (base : V → Bool) (n j : Nat) :=
  let t := rings I A l g base n j
  let w := Meter.walk (Meter.walk makeTrip) t.out
  (⟨w.out,t.work+w.work+4⟩ : Result _)

theorem close_eq (I : Instance V) (A : V → Bool) (l g : Rat) (base : V → Bool) (n j : Nat) :
    (closeRings I A l g base n j).out = catalogAt I A l g base n := by
  simp only [closeRings,rings_eq,Meter.walk_out,makeTrip,catalogAt]

def closeCost (N j n : Nat) :=
  ringsRate N j n+counted ((Reserve.choices N)^n) (counted n (12*(2*N+4+1)))+4

theorem close_le (I : Instance V) (A : V → Bool) (pos : 0 ≤ l) (g : Rat)
    (base : V → Bool) (n j : Nat) :
    (closeRings I A l g base n j).work ≤ closeCost I.vertices.length j n := by
  simp only [closeRings,rings_eq]
  refine Nat.add_le_add_right (Nat.add_le_add (rings_le I A pos g base n j)
    (mapped (Reserve.menu_size I A pos g base n) ?_).work) _
  intro rs h
  obtain ⟨eq,sub⟩ := system_length h
  exact (mapped (Nat.le_of_eq eq) (fun r m => Nat.mul_le_mul_left 12
    (Nat.add_le_add_right (ring_size (sub m)) 1))).work

theorem close_poly {f : Nat → Nat} (h : Poly f) (n : Nat) :
    Poly fun N => closeCost N (f N) n :=
  ((rings_poly h n).plus (counted_poly (Reserve.fixed_power n)
    (counted_poly (constant n) ((constant 12).times
      ((((constant 2).times input).plus (constant 4)).plus (constant 1)))))).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
