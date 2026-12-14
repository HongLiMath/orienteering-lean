import Orienteering.BandAxisZoneRate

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


/-- The edges in a move are stored explicitly. For each prefix
extension the same edge is prepended to both sides of every move
that was made on the suffix. -/
def onTrip (h x y : V) : Pairs V → Result (Moves V)
  | [] => ⟨[([],[(x,h),(h,y)])],8⟩
  | e::es =>
    let t := onTrip h e.2 y es
    ⟨([(x,h),(h,y)],[e,(e.2,h),(h,y)]) :: lifted (e :: ·) t.out,
      t.work+8*t.out.length+16⟩

omit [DecidableEq V] in
theorem trip_eq (h x y : V) (es : Pairs V) :
    (onTrip h x y es).out = Series.redirect h x y es := by
  induction es generalizing x with
  | nil => rfl
  | cons e es ih => simp only [onTrip,Series.redirect,ih]

omit [DecidableEq V] in
theorem trip_le (h x y : V) (le : es.length ≤ k) :
    (onTrip h x y es).work ≤ 8+es.length*(8*(k+1)+16) := by
  induction es generalizing x with
  | nil => simp [onTrip]
  | cons e es ih =>
    rw [List.length_cons] at le
    specialize ih e.2 (by omega)
    rw [onTrip,List.length_cons,Nat.succ_mul es.length]
    dsimp only
    rw [trip_eq,redirect_size]
    omega

def liftCost (k : Nat) := 32*(k+4)*(k+4)

omit [DecidableEq V] in
theorem liftCost_mono (le : n ≤ m) : liftCost n ≤ liftCost m :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right le 4)) (Nat.add_le_add_right le 4)

theorem lift_poly {f : Nat → Nat} (a : Poly f) : Poly fun N => liftCost (f N) :=
  let t := a.plus (constant 4)
  ((constant 32).times t).times t

/-- At each step, materialize the arc list of the remaining trips
once. Each side of the first list of moves is copied once. The
second list only needs the two spokes prepended. -/
def toHub (h : V) : List (Trip V) → Result (Moves V)
  | [] => ⟨[],1⟩
  | t::ts =>
    let r := onTrip h t.src t.dst t.arcs
    let u := toHub h ts
    let tail := arcs ts
    ⟨lifted (· ++ tail) r.out ++ lifted ([(t.src,h),(h,t.dst)] ++ ·) u.out,
      r.work+u.work+liftCost (weight (t::ts))⟩

omit [DecidableEq V] in
theorem hub_eq (h : V) (ts : List (Trip V)) : (toHub h ts).out = convert h ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [toHub,trip_eq,convert,ih]

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
