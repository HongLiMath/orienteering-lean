import Orienteering.BandAxisPlainReturn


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

open Accuracy (times stepSize extent rounds)
variable {cnf : Series.Landmarks.Config} {guess : Series.Landmarks.Guess V}
    {points marks lo₀ hi₀ : List V} {wp : 0 < cnf.width}

open Carve.Band.Boundary.Whole.Sweep.Metered
variable {items : List (Plain V)} {pl : Plain V} {p₀ : Port V}


def makePlain (I : Instance V) (L : DP.Labels V) (a : V) (R limit : Rat)
    (k i j : Nat) (y : V) : Result (Plain V) :=
  let x := L.vertex i
  let n := I.vertices.length
  let J := field I a x y R limit (L.past i) (L.past j)
  let z := copyData J 32 (64*(n+k+1))
  ⟨⟨z.out,x,y,i,j,back x (Loops.ball I x limit)⟩,z.work+64*(n+k+1)⟩

def plainItems (I : Instance V) (a b : V) (R limit : Rat) (ports : List (Port V)) :=
  let L := Loops.labels I a b ports
  let k := ports.length+2
  let ids := List.range k
  charged (16*k) (collect (fun i => collect (fun j =>
    Meter.walk (makePlain I L a R limit k i j) I.vertices) ids) ids)

theorem items_eq (I : Instance V) (a b : V) (R limit g : Rat) (ports : List (Port V)) :
    (plainItems I a b R limit ports).out.map (Plain.query g (rounds I.vertices.length)) =
      fieldQueries I a b ports R limit g := by
  simp only [plainItems,charged,collect_out,walk_out,List.map_flatMap,List.map_map,
    Function.comp_def,Plain.query,makePlain,copy_eq,fieldQueries,fieldQuery]

theorem items_order (I : Instance V) (a b : V) (R limit : Rat) (ports : List (Port V))
    (h : pl ∈ (plainItems I a b R limit ports).out) :
    pl.data.vertices.length = I.vertices.length := by
  simp only [plainItems,charged,collect_out,walk_out] at h
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hi
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hj
  simp only [makePlain,copy_eq]
  rfl

def itemsWork (N k : Nat) :=
  let a := 64*(N+k+1)
  16*k+repeated k (repeated k (counted N (copyWork N 32 a+a)))+4

theorem items_le (I : Instance V) (a b : V) (R limit : Rat)
    (sz : ports.length+2 ≤ k) :
    Fits (plainItems I a b R limit ports) (itemsWork I.vertices.length k) := by
  let N := I.vertices.length
  let w := 64*(N+(ports.length+2)+1)
  let u := 64*(N+k+1)
  have le : w ≤ u := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.add_le_add_left sz _))
  have cnt : (List.range (ports.length+2)).length ≤ k := by rw [List.length_range]; exact sz
  refine charge_le (Nat.mul_le_mul_left _ sz) (fits_collect cnt (fun i _ =>
    fits_collect cnt (fun j _ => mapped (Nat.le_refl _) (fun y _ => ?_))))
  let L := Loops.labels I a b ports
  let J := field I a (L.vertex i) y R limit (L.past i) (L.past j)
  refine Nat.add_le_add (Nat.le_trans (copy_le J 32 w) ?_) le
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left N
      (Nat.add_le_add_right (Nat.add_le_add_right le 1) 2)) 1) 2) _) 4

theorem items_poly {f : Nat → Nat} (p : Poly f) : Poly fun N => itemsWork N (f N) :=
  let a := (constant 64).times ((input.plus p).plus (constant 1))
  let u := counted_poly input ((copy_poly input (constant 32) a).plus a)
  (((constant 16).times p).plus (repeated_poly p (repeated_poly p u))).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
