import Orienteering.BandAxisRingTables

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


def edgeSteps (x y : V) : Pairs V → Result (Moves V)
  | [] => ⟨[],1⟩
  | e::es =>
    if es.isEmpty then ⟨[],2⟩ else
    let u := edgeSteps e.2 y es
    ⟨([(x,y)],[e,(e.2,y)]) :: lifted (e :: ·) u.out,u.work+8*u.out.length+12⟩

omit [DecidableEq V] in
theorem step_eq (x y : V) (es : Pairs V) :
    (edgeSteps x y es).out = Loops.expand x y es := by
  induction es generalizing x with
  | nil => rfl
  | cons e es ih =>
    cases es with
    | nil => rfl
    | cons f fs =>
      rw [edgeSteps,Loops.expand]
      simp only [List.isEmpty_cons,Bool.false_eq_true,if_false,ih]

omit [DecidableEq V] in
theorem step_le (x y : V) (h : es.length ≤ k) :
    (edgeSteps x y es).work ≤ 2+es.length*(8*k+12) := by
  induction es generalizing x with
  | nil => simp [edgeSteps]
  | cons e es ih =>
    have len : es.length ≤ k := by rw [List.length_cons] at h; omega
    specialize ih e.2 len
    rw [edgeSteps,List.length_cons,Nat.succ_mul es.length]
    split
    · simp
    dsimp only
    rw [step_eq]
    have := Loops.expand_size e.2 y es
    omega

def openTrip (t : Trip V) : Result (Moves V) :=
  if t.arcs.isEmpty then ⟨[],2⟩ else
  let p := edgeSteps t.src t.src t.arcs
  ⟨([],[(t.src,t.src)])::p.out,p.work+6⟩

omit [DecidableEq V] in
theorem open_eq (t : Trip V) : (openTrip t).out = Loops.attach t := by
  unfold openTrip Loops.attach
  split
  · rfl
  simp only [step_eq]

omit [DecidableEq V] in
theorem open_le (h : t₀.arcs.length ≤ k) :
    (openTrip t₀).work ≤ 2+k*(8*k+12)+6 := by
  unfold openTrip
  split
  · dsimp only; omega
  exact Nat.add_le_add_right (Nat.le_trans (step_le _ _ h)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)) _

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
