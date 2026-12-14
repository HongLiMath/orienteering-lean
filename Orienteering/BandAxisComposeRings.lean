import Orienteering.BandAxisRingOrders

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


def fixedOrder (es : Pairs V) (ts us : List (Trip V)) :=
  let t := extendBy es us
  let a := arcs us
  let b := arcs ts
  let out := t.out ++ [(es++a,es++b)]
  (⟨out,t.work+16*(es.length+weight ts+weight us+t.out.length+1)⟩ : Result _)

def fixedRate (k K : Nat) :=
  (1+K*extendRate k)+16*(k+(k+2*K)+(k+2*K)+(k+K)+1)+(k+K+1)

omit [DecidableEq V] in
theorem fixed_le (len : es.length+(arcs ts).length ≤ k) (sz : ts.length ≤ K)
    (m : us ∈ orders ts) : Fits (fixedOrder es ts us) (fixedRate k K) := by
  have eq := Loops.ordered m
  have s := eq.length_eq
  have a := (arcs_perm eq).length_eq
  have w := Nat.le_trans (extend_le (es := es) (ts := us) (k := k) (by omega))
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (show us.length ≤ K by omega)) _)
  have t : (extendBy es us).out.length ≤ k+K := by
    rw [extend_eq]
    exact Nat.le_trans (put_size ..) (by omega)
  have b : es.length+weight ts+weight us+(extendBy es us).out.length+1 ≤
      k+(k+2*K)+(k+2*K)+(k+K)+1 := by unfold weight; omega
  refine ⟨Nat.le_trans (Nat.add_le_add w (Nat.mul_le_mul_left 16 b)) (Nat.le_add_right ..),?_⟩
  simp only [fixedOrder,List.length_append,List.length_cons,List.length_nil]
  exact Nat.le_trans (Nat.add_le_add_right t 1) (Nat.le_add_left ..)

def composeOrders (es : Pairs V) (ts : List (Trip V)) :=
  let u := placements ts
  let v := collect (fixedOrder es ts) u.out
  (⟨v.out,u.work+v.work+3⟩ : Result _)

omit [DecidableEq V] in
theorem compose_eq (es : Pairs V) (ts : List (Trip V)) :
    (composeOrders es ts).out = Loops.build es ts := by
  simp only [composeOrders,collect_out,placements_eq,fixedOrder,extend_eq,Loops.build]

def composeCost (k K : Nat) :=
  2+K*orderStep K+repeated (2^K) (fixedRate k K)+3

omit [DecidableEq V] in
theorem compose_le (len : es.length+(arcs ts).length ≤ k) (sz : ts.length ≤ K) :
    Fits (composeOrders es ts) (composeCost k K) := by
  have w := Nat.le_trans (placements_le sz)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ sz) _)
  have num := Nat.le_trans (orders_size ts) (Nat.pow_le_pow_right (by decide) sz)
  have x := fits_collect num (fun _ m => fixed_le len sz m)
  simp only [composeOrders,placements_eq]
  exact ⟨Nat.add_le_add_right (Nat.add_le_add w x.work) _,
    Nat.le_trans x.size (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_right ..))⟩

theorem compose_poly {f : Nat → Nat} (p : Poly f) (K : Nat) :
    Poly fun N => composeCost (f N) K := by
  have b := p.plus (constant (2*K))
  have a := p.plus (constant K)
  have c := (constant 16).times ((((p.plus b).plus b).plus a).plus (constant 1))
  have r := (((constant 1).plus ((constant K).times (extend_rate_poly p))).plus c).plus
    (a.plus (constant 1))
  exact ((constant _).plus (repeated_poly (constant _) r)).plus (constant 3)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
