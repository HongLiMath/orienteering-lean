import Orienteering.BandAxisPricePair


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


/-- A predicate can compare two representatives by scanning their
boards, test two sides per gap, or check every group in the layout.
Each group tests at most M centers. -/
def testPrice (c : Parameters) (N : Nat) :=
  64*(N+1+(c.M+1)*(windowsAt c+1))

def moveRoom (c : Parameters) (N : Nat) :=
  motionCap N (tasks c) (windowsAt c) (windowsAt c)

def runPair (c : Parameters) (u : Query V) (limit η : Rat) (m : Nat) (t : Rat × Rat) :=
  let v := requestMotion c u t.1 t.2 limit
  let z := @useMotion u.task.U u.task.eq u.task.data u.task.keep u.plan u.scheme t.1 t.2 η
    (testPrice c u.task.data.vertices.length) m v.out
  charged v.work z

omit [DecidableEq V] in
theorem run_pair_eq (c : Parameters) (u : Query V) (limit η : Rat) (m : Nat) (t : Rat × Rat) :
    (runPair c u limit η m t).out =
      @Loops.combined u.task.U u.task.eq u.task.data u.task.keep u.plan u.scheme
        t.1 t.2 η limit m u.n u.precision u.layout := by
  letI := u.task.eq
  simp only [runPair,charged,requestMotion,change_layout_eq]
  exact use_motion_eq u.task.data u.task.keep u.plan u.scheme t.1 t.2 η limit _ m u.n
    u.precision u.layout

def pairBudget (c : Parameters) (N : Nat) :=
  requestMotionCost c N+
    useRate N (N+c.M) (moveRoom c N) (testPrice c N) (countAt c N) (leftRings c) (rightRings c)+4

omit [DecidableEq V] in
theorem run_pair_le (h : Shape c N u) (empty : u.plan.H = []) (depth : depthOf u.layout ≤ c.M)
    (lo : 0 ≤ l) (hi : 0 ≤ r) (limit η : Rat) :
    Fits (runPair c u limit η (countAt c N) (l,r)) (pairBudget c N) := by
  letI := u.task.eq
  have b : PlanSize u.plan (N+c.M) :=
    ⟨by rw [empty]; exact Nat.zero_le _,Nat.le_trans h.gaps (Nat.le_add_left ..),
      Nat.le_trans (Nat.le_of_eq h.cuts) (Nat.le_add_right ..)⟩
  have a := motion_size u.task.data u.task.keep u.plan.x l r limit u.n u.precision (areaTest c)
    h.units h.jobs h.links
  have w := use_motion_le u.task.data u.task.keep u.scheme lo hi b a η (testPrice c N) (countAt c N)
  rw [h.size,h.small,h.large] at w
  unfold runPair
  dsimp only
  rw [h.size]
  exact charge_le (motion_le h depth lo hi limit) w

theorem test_price_poly (c : Parameters) : Poly (testPrice c) :=
  (constant 64).times (Poly.succ.plus (constant _))

theorem pair_budget_poly (c : Parameters) : Poly (pairBudget c) :=
  let q : Poly (moveRoom c) := motion_poly (constant _) (constant _) (constant _)
  let w := use_poly (input.plus (constant c.M)) q (test_price_poly c) (countAt_poly c)
    (leftRings c) (rightRings c)
  ((motion_cost_poly c).plus w).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
