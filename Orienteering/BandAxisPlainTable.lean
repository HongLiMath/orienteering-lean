import Orienteering.BandAxisPlainItems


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


def plainTable (items : List (Plain V)) (limit η : Rat) (m k : Nat) :=
  let jobs := items.map (fun z => (Plain.query η k z).task)
  let prices := Fields.table jobs limit η m
  (⟨neighbors prices.out,prices.work+16*(items.length+prices.out.length+1)⟩ : Result _)

theorem plain_table_spec (eq : items.map (Plain.query book.mesh k) = book.queries)
    (sz : Param.Size book.tasks book.times K) :
    let t := plainTable items book.limit book.mesh book.times k
    t.out = neighbors book.grid ∧ t.work ≤ pricesCost K := by
  intro t
  have jobs : items.map (fun z => (Plain.query book.mesh k z).task) = book.tasks := by
    rw [Book.tasks,← eq,List.map_map]; rfl
  have ct := sz.jobs
  rw [← jobs,List.length_map] at ct
  simp only [t,plainTable,jobs,Fields.table_eq]
  exact ⟨rfl,Nat.add_le_add (Fields.table_le sz book.limit book.mesh)
    (Nat.mul_le_mul_left 16 (Nat.add_le_add_right
      (Nat.add_le_add ct (grid_count sz book.limit book.mesh)) 1))⟩

def usePlain (items : List (Plain V)) (limit η : Rat) (m k : Nat) :=
  let t := plainTable items limit η m k
  charged t.work (collect (sendPlain η η m t.out) items)

def plainWork (N U K : Nat) :=
  pricesCost K+repeated U (plainSend N (times N) (gridCount K))+4

theorem use_plain_spec (eq : items.map (Plain.query book.mesh k) = book.queries)
    (sz : Param.Size book.tasks book.times K) (count : book.queries.length ≤ U)
    (steps : book.times = times N) (ord : ∀ z ∈ items, z.data.vertices.length = N) :
    let t := usePlain items book.limit book.mesh book.times k
    t.out = emitted book ∧ Fits t (plainWork N U K) := by
  intro t
  have prices := plain_table_spec eq sz
  unfold t usePlain
  dsimp only
  rw [prices.1]
  constructor
  · simp only [charged,collect_out,Book.grid,send_plain_eq _ _ _ _ _ k,emitted]
    rw [← eq,List.flatMap_map]
  rw [← eq,List.length_map] at count
  refine charge_le prices.2 (fits_collect count (fun z mz => ?_))
  have h := send_plain_le z book.mesh (Nat.le_trans (neighbor_length _)
    (grid_count sz book.limit book.mesh))
  rw [ord z mz] at h
  rw [← steps]
  exact h

theorem plain_work_poly {f g : Nat → Nat} (x : Poly f) (y : Poly g) :
    Poly fun N => plainWork N (f N) (g N) :=
  let w := plain_send_poly Accuracy.times_poly (composed grid_poly y)
  ((composed prices_poly y).plus (repeated_poly x w)).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
