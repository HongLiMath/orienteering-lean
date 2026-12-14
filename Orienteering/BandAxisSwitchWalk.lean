import Orienteering.BandAxisRedirectWalk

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


def tripRate (k : Nat) := 8+k*(8*(k+1)+16)+liftCost k

omit [DecidableEq V] in
theorem hub_le (h : V) (le : weight ts ≤ k) :
    (toHub h ts).work ≤ 1+ts.length*tripRate k := by
  induction ts with
  | nil => simp [toHub]
  | cons t ts ih =>
    have wt : weight (t::ts) = t.arcs.length+2+weight ts := by
      simp only [weight,arcs,List.flatMap_cons,List.length_append,List.length_cons]; omega
    have len : t.arcs.length ≤ k := by omega
    have u := Nat.le_trans (trip_le h t.src t.dst len) (Nat.add_le_add_left
      (Nat.mul_le_mul_right (8*(k+1)+16) len) _)
    have v := liftCost_mono le
    specialize ih (by omega)
    rw [toHub,List.length_cons,Nat.succ_mul ts.length]
    unfold tripRate at ih ⊢
    dsimp only
    omega

def changeGroup (h : V) (ts us : List (Trip V)) :=
  let l := toHub h ts
  let r := toHub h us
  let t := (spokes h ts,spokes h us)
  (⟨l.out++t::r.out,l.work+r.work+16*(weight ts+weight us+1)⟩ : Result _)

omit [DecidableEq V] in
theorem change_eq (h : V) (ts us : List (Trip V)) :
    (changeGroup h ts us).out = connect h ts us := by
  simp only [changeGroup,hub_eq,connect]

def groupRate (k : Nat) := (1+k*tripRate k)+(1+k*tripRate k)+16*(k+k+1)

omit [DecidableEq V] in
theorem change_le (h : V) (a : weight ts ≤ k) (b : weight us ≤ k) :
    (changeGroup h ts us).work ≤ groupRate k := by
  have one : ts.length ≤ k := by unfold weight at a; omega
  have two : us.length ≤ k := by unfold weight at b; omega
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.le_trans (hub_le h a) (Nat.add_le_add_left (Nat.mul_le_mul_right _ one) _))
    (Nat.le_trans (hub_le h b) (Nat.add_le_add_left (Nat.mul_le_mul_right _ two) _)))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add a b) 1))

theorem group_rate_poly {f : Nat → Nat} (p : Poly f) : Poly fun n => groupRate (f n) := by
  have t := ((constant 8).times (p.plus (constant 1))).plus (constant 16)
  have step := ((constant 8).plus (p.times t)).plus (lift_poly p)
  have one := (constant 1).plus (p.times step)
  exact (one.plus one).plus ((constant 16).times ((p.plus p).plus (constant 1)))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
