import Orienteering.BandAxisLoopSteps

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


def extendBy (es : Pairs V) : List (Trip V) → Result (Moves V)
  | [] => ⟨[],1⟩
  | t::ts =>
    let a := openTrip t
    let b := Meter.walk (fun e : Pairs V × Pairs V =>
      ⟨(es++e.1,es++e.2),8*(es.length+1)⟩) a.out
    let c := extendBy (es++t.arcs) ts
    ⟨b.out++c.out,a.work+b.work+c.work+8*(es.length+b.out.length+1)⟩

omit [DecidableEq V] in
theorem extend_eq (es : Pairs V) (ts : List (Trip V)) :
    (extendBy es ts).out = Loops.put es ts := by
  induction ts generalizing es with
  | nil => rfl
  | cons t ts ih => simp only [extendBy,walk_out,open_eq,ih,Loops.put,lifted]

def extendRate (k : Nat) :=
  (2+k*(8*k+12)+6)+counted (k+1) (8*(k+1))+8*(k+(k+1)+1)

omit [DecidableEq V] in
theorem extend_le (h : es.length+(arcs ts).length ≤ k) :
    (extendBy es ts).work ≤ 1+ts.length*extendRate k := by
  induction ts generalizing es with
  | nil => simp [extendBy]
  | cons t ts ih =>
    rw [arcs,List.flatMap_cons,List.length_append] at h
    have head : t.arcs.length ≤ k := by omega
    have len : es.length ≤ k := by omega
    have a := open_le head
    have c : (openTrip t).out.length ≤ k+1 := by
      rw [open_eq]
      exact Nat.le_trans (Loops.attach_size t) (Nat.add_le_add_right head 1)
    let f := fun e : Pairs V × Pairs V =>
      (⟨(es++e.1,es++e.2),8*(es.length+1)⟩ : Result _)
    have b := (mapped (f := f) c (fun _ _ =>
      Nat.mul_le_mul_left 8 (Nat.add_le_add_right len 1))).work
    have z := Nat.mul_le_mul_left 8 (Nat.add_le_add_right (Nat.add_le_add len c) 1)
    specialize ih (es := es++t.arcs) (by rw [List.length_append]; unfold arcs; omega)
    rw [extendBy,List.length_cons,Nat.succ_mul ts.length]
    simp only [Meter.walk_out,List.length_map]
    unfold extendRate at ih ⊢
    unfold f at b
    omega

theorem extend_rate_poly {f : Nat → Nat} (p : Poly f) : Poly fun n => extendRate (f n) :=
  let t := (((constant 2).plus (p.times (((constant 8).times p).plus (constant 12)))).plus (constant 6))
  let q := p.plus (constant 1)
  (t.plus (counted_poly q ((constant 8).times q))).plus
    ((constant 8).times ((p.plus q).plus (constant 1)))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
