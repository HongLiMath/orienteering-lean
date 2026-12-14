import Orienteering.BandAxisRingSlice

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


def slices (I : Instance V) (A : V → Bool) (l g : Rat) (base : V → Bool) (j : Nat) :=
  let r := Meter.evaluate I A l
  let fs := r.out.periods
  let tree : Wood V := ⟨r.out.last.rep,Growth.edges r.out⟩
  let bs := increments fs
  let v := Meter.walk (firstSlice I tree g base (blockVisit I.vertices.length j)) bs
  let setup := 32*(fs.length+bs.length+1)*(I.vertices.length+1)
  (⟨v.out.filterMap id,r.work+v.work+setup⟩ : Result _)

theorem slices_eq (I : Instance V) (A : V → Bool) (l g : Rat) (base : V → Bool) (j : Nat) :
    (slices I A l g base j).out = Reserve.catalog I A l g base := by
  have eq : (⟨(Growth.run I A l).last.rep,Growth.edges (Growth.run I A l)⟩ : Wood V) =
    completeTree I A l := rfl
  simp only [slices,Meter.evaluate_eq,Meter.walk_out,eq,slice_eq,List.filterMap_map,
    Function.comp_def,id,Reserve.catalog]

def sliceListWork (N j : Nat) :=
  Meter.limit N + counted (frameRoom N) (sliceCost N (blockVisit N j))+
    32*(3*N+frameRoom N+1)*(N+1)

theorem slices_le (I : Instance V) (A : V → Bool) (pos : 0 ≤ l) (g : Rat) (base : V → Bool)
    (j : Nat) : (slices I A l g base j).work ≤ sliceListWork I.vertices.length j := by
  have size := frame_room I A pos
  have steps := Growth.length_bound I A pos
  have tree : (completeTree I A l).links.length ≤ 3*I.vertices.length :=
    Nat.le_trans (List.length_filterMap_le ..) steps
  have costs := mapped size (fun b _ => slice_le I tree g base (blockVisit I.vertices.length j) b)
  simp only [slices,Meter.evaluate_eq]
  exact Nat.add_le_add (Nat.add_le_add (Meter.evaluate_bound I A pos) costs.work)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.add_le_add steps size) 1)))

theorem frame_poly_bound : Poly frameRoom :=
  ((constant 3).times input).times input

theorem slice_list_poly {f : Nat → Nat} (p : Poly f) :
    Poly fun N => sliceListWork N (f N) := by
  have b := frame_poly_bound
  have h := ((((constant 16).times Poly.succ).plus ((constant 2).times p)).plus (constant 64))
  have q := counted_poly b (slice_poly h)
  have k := ((constant 32).times ((((constant 3).times input).plus b).plus (constant 1))).times Poly.succ
  exact (Meter.limit_poly.plus q).plus k

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
