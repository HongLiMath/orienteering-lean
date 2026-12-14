import Orienteering.BandAxisLinkCheck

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

open Wood.Measure


def chordPort (I : Instance V) (x : V) (qs es : Pairs V) :=
  let a := selectAll (linked I es x) (qs.flatMap (fun e => [e.1,e.2]))
  (⟨a.out.headD x,a.work+8*(qs.length+1)⟩ : Result V)

def findChord (I : Instance V) (x y : V) (qs es : Pairs V) :=
  let f := linked I es x y
  let a := chordPort I x qs es
  let b := chordPort I y qs es
  (⟨if f.out then (x,x) else (a.out,b.out),f.work+a.work+b.work+5⟩ : Result _)

theorem chord_eq (I : Instance V) (x y : V) (qs es : Pairs V) :
    (findChord I x y qs es).out = Gap.chord I x y qs es := by
  simp only [findChord,chordPort,select_out,linked_eq,Gap.chord,Gap.port,Gap.contacts,
    decide_eq_true_eq]

def portRate (n : Nat) := spanWork (2*n) (linkRate n)+8*(n+1)

def chordRate (n : Nat) := linkRate n+portRate n+portRate n+5

theorem chord_le (hi : I.vertices.length ≤ n) (len : es.length ≤ n)
    (cnt : qs.length ≤ n) (x y : V) :
    (findChord I x y qs es).work ≤ chordRate n := by
  have eq (as : Pairs V) :
      (as.flatMap (fun e => [e.1,e.2])).length = 2*as.length := by
    induction as with
    | nil => rfl
    | cons e as ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,ih,List.length_nil]
      omega
  have bound (v : V) : (chordPort I v qs es).work ≤ portRate n := by
    have c := Nat.le_trans (Nat.le_of_eq (eq qs)) (Nat.mul_le_mul_left _ cnt)
    exact Nat.add_le_add (select_work c (linked_le hi len v))
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ cnt))
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (linked_le hi len x y)
    (bound x)) (bound y)) _

theorem chord_poly {f : Nat → Nat} (p : Poly f) : Poly fun N => chordRate (f N) :=
  let a := (span_poly ((constant 2).times p) (link_poly p)).plus
    ((constant 8).times (p.plus (constant 1)))
  (((link_poly p).plus a).plus a).plus (constant 5)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
