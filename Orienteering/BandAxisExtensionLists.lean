import Orienteering.BandAxisUseBank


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


def fromPaths (I : Instance V) (A : V → Bool) (b : Completion.Plan V) (l r limit : Rat)
    (n p : Nat) (d : Layout V) : Motion V :=
  ⟨runPaths I A l limit n p d,runPaths I A r limit n p d,runChanges I A b.x l r limit n p d⟩

def allExtensions (I : Instance V) (A : V → Bool) (b : Completion.Plan V)
    (l r η : Rat) (j m : Nat) (v : Motion V) (ls hs bs : List (List (Trip V))) :=
  collect (fun ts => collect (fun us =>
    let a := interleave v ts us
    charged a.work (collect (addReserve I A b l r η j m a.out) bs)) hs) ls

theorem extensions_eq (I : Instance V) (A : V → Bool) (b : Completion.Plan V) (cfg : Scheme V)
    (l r η limit : Rat) (j m n p : Nat) (d : Layout V) :
    (allExtensions I A b l r η j m (fromPaths I A b l r limit n p d)
      (Loops.pool I A cfg l) (Loops.pool I A cfg r) (Loops.bank I A cfg l r)).out =
    Loops.extensions I A b cfg l r η limit m n p d := by
  simp only [allExtensions,collect_out,charged,add_reserve_eq,fromPaths,interleave,extend_eq,
    Loops.extensions,Loops.withLoops,Loops.sequence,Loops.endpoint]

def extensionRate (N h k j m P Z K U : Nat) :=
  let g := ringEdges N K
  repeated P (repeated P (interCost k g K+
    repeated Z (reserveRate N h (interCap k g K) j m U)+4))

theorem extensions_le (I : Instance V) (A : V → Bool) (lo : 0 ≤ l) (hi : 0 ≤ r)
    (cb : PlanSize b h) (sz : SmallMotion u₁ k)
    (left : (Loops.pool I A cfg l).length ≤ P) (right : (Loops.pool I A cfg r).length ≤ P)
    (res : (Loops.bank I A cfg l r).length ≤ Z) (η : Rat) (j m : Nat) :
    Fits (allExtensions I A b l r η j m u₁ (Loops.pool I A cfg l)
      (Loops.pool I A cfg r) (Loops.bank I A cfg l r))
      (extensionRate I.vertices.length h k j m P Z cfg.small cfg.large) := by
  refine fits_collect left fun ts ht => fits_collect right fun us hu => ?_
  have a := pool_length ht
  have d := pool_length hu
  have z := inter_le sz a.1 a.2 d.1 d.2
  exact charge_le z.1 (fits_collect res fun _ mem =>
    add_reserve_le I A lo hi cb z.2 mem η j m)

theorem extensions_poly {a b c d e f : Nat → Nat} (p : Poly a) (q : Poly b) (r : Poly c)
    (s : Poly d) (t : Poly e) (z : Poly f) (K U : Nat) :
    Poly fun N => extensionRate N (a N) (b N) (c N) (d N) (e N) (f N) K U :=
  let w := inter_poly q (ring_edges_poly K) K
  let v := repeated_poly z (reserve_rate_poly p w.2 r s U)
  repeated_poly t (repeated_poly t ((w.1.plus v).plus (constant 4)))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
