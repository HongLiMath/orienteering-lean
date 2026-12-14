import Orienteering.BandAxisForestMenu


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


def oneEnd (I : Instance V) (A : V → Bool) (b : Completion.Plan V)
    (l : Rat) (j : Nat) (es : Pairs V) (ts : List (Trip V)) :=
  let q := ordinaryOffers I A (reroute b (es++arcs ts)) l j
  charged (12*(es.length+weight ts+1)) q

def endList (I : Instance V) (A : V → Bool) (b : Completion.Plan V) (l : Rat) (j : Nat)
    (es : Pairs V) (choices : List (List (Trip V))) :=
  collect (oneEnd I A b l j es) choices

theorem end_list_eq (I : Instance V) (A : V → Bool) (b : Completion.Plan V) (cfg : Scheme V)
    (l D : Rat) (j n p : Nat) (d : Layout V) :
    (endList I A b l j (runPaths I A l D n p d) (Loops.pool I A cfg l)).out =
      Loops.endpoints I A b cfg l D n p d := by
  simp only [endList,collect_out,oneEnd,charged,ordinary_eq,Loops.endpoints,Loops.endpoint]

def endListRate (N h k j P K : Nat) :=
  repeated P (12*(k+(ringEdges N K+2*K)+1)+
    ordinaryCost N (forestRoom N h (k+ringEdges N K)) j+4)

theorem end_list_le (I : Instance V) (A : V → Bool) (lo : 0 ≤ l) (cb : PlanSize b h)
    (sz : es.length ≤ k) (ct : (Loops.pool I A cfg l).length ≤ P) (j : Nat) :
    Fits (endList I A b l j es (Loops.pool I A cfg l))
      (endListRate I.vertices.length h k j P cfg.small) := by
  refine fits_collect ct (fun ts m => ?_)
  have u := pool_length m
  have c := Nat.add_le_add u.2 (Nat.mul_le_mul_left 2 u.1)
  have d : (es++arcs ts).length ≤ k+ringEdges I.vertices.length cfg.small := by
    rw [List.length_append]; exact Nat.add_le_add sz u.2
  exact charge_le (Nat.mul_le_mul_left 12 (Nat.succ_le_succ (Nat.add_le_add sz c)))
    (end_room I A lo cb d j)

theorem ring_edges_poly (K : Nat) : Poly fun N => ringEdges N K :=
  (constant K).times (((constant 2).times input).plus (constant 4))

theorem end_list_poly {a b c d : Nat → Nat} (p : Poly a) (q : Poly b) (r : Poly c) (s : Poly d)
    (K : Nat) : Poly fun N => endListRate N (a N) (b N) (c N) (d N) K :=
  let e := ring_edges_poly K
  let len := (constant 12).times ((q.plus (e.plus (constant (2*K)))).plus (constant 1))
  repeated_poly s ((len.plus (ordinary_poly (forest_room_poly p (q.plus e)) r)).plus (constant 4))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
