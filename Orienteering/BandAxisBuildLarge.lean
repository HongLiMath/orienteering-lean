import Orienteering.BandAxisLandmarkOffers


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

variable {d₁ : Landmark.Settings V} {f₂ f₃ : Landmark.Proposal V}
    {task : Landmarks.Task V} {lg : List (Landmark.Entry V)} {cheap : Bool}
    {m₁ m₂ n₁ n₂ : Nat} {edges₀ : Pairs V}

variable {fs₁ fs₂ : List (Landmark.Proposal V)} {p₁ p₂ : Growth.Record V}
    {D₁ D₂ : Nat}


/-- The fixed interval walks depend on their port addresses. First
prepare the ports, then fill the walks at those addresses, and finally
install the field queries and the fixed walks on the same board. -/
def buildLarge (c : Config) (I : Instance V) (a b : V) (R : Rat) :=
  let u := largePorts c I a R
  let ids := frame I a b u.out []
  let f := fixedOffers c I a b R ids.out.1
  let z := draw I a b u.out f.out (fieldOutput I a b R)
  (⟨z.out.2,u.work+ids.work+f.work+z.work+16⟩ : Result _)

def largeWork (c : Config) (N : Nat) :=
  let k := c.portCount N+2
  let z := drawCost N k (largeRows c N) (largeVolume c N) (fieldBudget c N)
  largePortWork c N+frameCost N k+fixedBudget c N k+z+16

theorem large_work_poly (c : Config) : Poly (largeWork c) :=
  let k := c.port_poly.plus (constant 2)
  let z := draw_poly input k (large_rows_poly c) (large_volume_poly c) (field_budget_poly c)
  ((((large_port_poly c).plus (frame_poly input k)).plus (fixed_budget_poly c k)).plus z).plus
    (constant 16)

set_option maxHeartbeats 450000 in
theorem build_large_spec (wp : 0 < cnf.width) (I : Instance V) (a b : V) (R : Rat) :
    (buildLarge cnf I a b R).out = (cnf.wholeBook I a b R).network I a b ∧
    (buildLarge cnf I a b R).work ≤ largeWork cnf I.vertices.length := by
  let d := cnf.draft I a b R
  have v := large_ports_spec cnf I a b R
  have card := large_card wp I a b R
  have sz : (borders I a b ++ d.extraPorts).length+2 ≤ cnf.portCount I.vertices.length+2 :=
    card.ports
  have f := frame_le I a b [] sz
  have fix := fixed_offers_le wp I a b R sz
  have issue := field_output_spec cnf I a b R
  have eq := draw_eq I a b d (issue := fieldOutput I a b R) issue.1
  have le := draw_le I a b d (issue := fieldOutput I a b R) card issue.1 issue.2.work
  simp only [buildLarge,v.1,frame_eq,fixed_offers_eq]
  exact ⟨congrArg Prod.snd eq,Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add v.2.work f) fix.work) le) _⟩

theorem build_network (q d : Nat) (I : Instance V) (a b : V) (hR : 0 < R) :
    let z := buildLarge (settingFor q d R) I a b R
    z.out = networks I (settingFor q d) a b R ∧
    z.work ≤ largeWork (settingFor q d 0) I.vertices.length := by
  intro z
  rw [networks,if_pos hR]
  exact build_large_spec (Landmarks.settings q d hR).wp I a b R

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
