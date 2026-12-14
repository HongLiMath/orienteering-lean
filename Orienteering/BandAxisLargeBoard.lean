import Orienteering.BandAxisFieldOutput
import Orienteering.BandAxisLandmarkGuesses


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

open Series.Landmarks
variable {ds₀ : List (Series.Landmarks.Guess V)} {fx : V → Bool}
   {price₀ : Rat} {key : Nat}


def largeRows (c : Config) (N : Nat) := c.baseCount N + fieldBudget c N
def largeVolume (c : Config) (N : Nat) := Payload.landSize c.n c.k N + Payload.plainSize N

theorem large_rows_poly (c : Config) : Poly (largeRows c) :=
  let p := c.port_poly.plus (constant 2)
  let f := (Poly.square.plus (p.times p)).plus (c.local_poly.times c.walk_poly)
  f.plus (field_budget_poly c)

theorem large_volume_poly (c : Config) : Poly (largeVolume c) :=
  (Payload.cap_poly ((constant 7).times (Landmark.all_poly c.n c.k))).plus plain_size_poly

theorem large_past (c : Config) (I : Instance V) (a b : V) (R : Rat)
    (h : p₀ ∈ (c.wholeBook I a b R).ports) : p₀.past.length ≤ I.vertices.length := by
  let N := I.vertices.length
  change p₀ ∈ borders I a b ++ (c.cutStates I a R ++
      cutPorts I a R (extent I R) (stepSize I R) (times N)) at h
  rcases List.mem_append.mp h with t|t
  · exact back_size I a b t
  rcases List.mem_append.mp t with t|t
  · obtain ⟨_,_,t⟩ := List.mem_flatMap.mp t
    obtain ⟨_,_,t⟩ := List.mem_flatMap.mp t
    obtain ⟨_,_,t⟩ := List.mem_flatMap.mp t
    obtain ⟨_,_,t⟩ := List.mem_flatMap.mp t
    obtain ⟨_,_,t⟩ := List.mem_flatMap.mp t
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp t
    exact List.length_filter_le ..
  obtain ⟨_,_,t⟩ := List.mem_flatMap.mp t
  obtain ⟨_,_,t⟩ := List.mem_flatMap.mp t
  obtain ⟨_,_,t⟩ := List.mem_flatMap.mp t
  obtain ⟨_,_,t⟩ := List.mem_flatMap.mp t
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp t
  exact List.length_filter_le ..

theorem large_card (wp : 0 < cnf.width) (I : Instance V) (a b : V) (R : Rat) :
    let N := I.vertices.length
    Card I (cnf.wholeBook I a b R) (cnf.portCount N+2) (largeRows cnf N) (largeVolume cnf N) := by
  intro N
  let z := cnf.wholeBook I a b R
  have t := field_output_spec cnf I a b R
  refine ⟨Nat.add_le_add_right (cnf.port_count I a b R) 2,fun _ h => large_past cnf I a b R h,?_,?_⟩
  · change (z.fixed ++ emitted z).length ≤ _
    rw [List.length_append,← t.1]
    exact Nat.add_le_add (Config.fixed_count wp I a b R) t.2.size
  intro p h
  rcases List.mem_append.mp h with h|h
  · have ex := fun q m => Payload.extras (I:=I) (a:=a) (t:=b) (R:=R)
      (ps:=z.ports) (p:=q) (Rat.le_of_lt wp) m
    exact Nat.le_trans (Payload.fixed (I:=I) (a:=a) (t:=b)
      (ps := (cnf.draft I a b R).extraPorts) ex h) (Nat.le_add_right ..)
  obtain ⟨q,mem,yes⟩ := List.mem_flatMap.mp h
  obtain ⟨x,y,lo,hi,i,j,rfl⟩ := cnf.queries_are_fields I a b R q mem
  exact Nat.le_trans (Payload.field_le yes) (Nat.le_add_left ..)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
