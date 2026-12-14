import Orienteering.BandAxisPlainMotion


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


structure Plain (V : Type) where
  data : Instance V
  x : V
  y : V
  i : Nat
  j : Nat
  restore : V → Option V

def Plain.query (g : Rat) (k : Nat) (z : Plain V) :=
  queryOf z.data (terminals z.x z.y) (plainPlan z.x z.y) (bareScheme g)
    (plainLayout z.x z.y) 1 k z.restore z.i z.j z.y

def submitPlain (z : Plain V) (e : DP.Arc V) :=
  (⟨submit z.i z.j z.y z.restore e,
    12*(z.data.vertices.length+1)*(e.emit.length+1)⟩ : Result _)

def sendPlain (g η : Rat) (m : Nat) (steps : List (Rat × Rat)) (z : Plain V) :=
  let a := plainRows z.data (terminals z.x z.y) z.x z.y g η m steps
  charged a.work (Meter.walk (submitPlain z) a.out)

theorem send_plain_eq (z : Plain V) (g η limit : Rat) (m k : Nat) (js : List Job) :
    (sendPlain g η m (neighbors (grid js limit η m)) z).out =
      (Plain.query g k z).emit js limit η m := by
  simp only [sendPlain,charged,walk_out,plain_rows_eq _ _ _ _ _ _ limit m 1 k js,submitPlain]
  rfl

def plainSend (N m K : Nat) :=
  let a := plainRate N m K
  a+counted a (12*(N+1)*(Payload.plainSize N+1))+4

theorem send_plain_le (z : Plain V) (g : Rat) (num : (neighbors (grid js limit η m)).length ≤ K) :
    Fits (sendPlain g η m (neighbors (grid js limit η m)) z) (plainSend z.data.vertices.length m K) := by
  have a := plain_rows_le z.data (terminals z.x z.y) z.x z.y g num
  refine charge_le a.work (mapped a.size (fun e mem => ?_))
  rw [plain_rows_eq _ _ _ _ _ _ limit m 1 1 js] at mem
  exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (Payload.plain_whole mem))

theorem plain_size_poly : Poly Payload.plainSize :=
  let r := ((constant 2).times input).plus (constant 4)
  Payload.cap_poly (((constant 1).times r).plus ((constant 4).times r))

theorem plain_send_poly {f g : Nat → Nat} (x : Poly f) (y : Poly g) :
    Poly fun N => plainSend N (f N) (g N) :=
  let a := plain_rate_poly x y
  let j := ((constant 12).times Poly.succ).times (plain_size_poly.plus (constant 1))
  (a.plus (counted_poly a j)).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
