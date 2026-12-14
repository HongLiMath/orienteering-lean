import Orienteering.BandAxisCutPath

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


open Carve.Band.Boundary.Generate (productRows product_eq)

def connects (I : Instance V) (gap : Gap.Slot V) (es : Pairs V) (e : V × V) :=
  let r := linked I es e.1 e.2
  (⟨gap.low e.1 && gap.high e.2 && r.out,r.work+12⟩ : Result _)

def findPair (I : Instance V) (gap : Gap.Slot V) (es : Pairs V) :=
  let a := productRows Prod.mk I.vertices I.vertices
  let d := Gap.part gap es
  let p := locate (connects I gap d) a.out
  (⟨p.out.getD (gap.l,gap.r),a.work+p.work+32*(es.length+1)⟩ : Result _)

theorem find_pair_eq (I : Instance V) (gap : Gap.Slot V) (es : Pairs V) :
    (findPair I gap es).out = Gap.pair I gap es := by
  have a : (fun e => (connects I gap (Gap.part gap es) e).out) = Gap.test I gap es := by
    funext e; simp only [connects,linked_eq,Gap.test]
  simp only [findPair,locate_eq,a,(product_eq ..).1,Gap.pair]

def pairRate (n : Nat) := n*(n*4+4)+1 + (n*n*(linkRate n+12+4)+1) + 32*(n+1)

theorem find_pair_le (hi : I.vertices.length ≤ n) (len : es.length ≤ n)
    (gap : Gap.Slot V) : (findPair I gap es).work ≤ pairRate n := by
  have a : (Gap.part gap es).length ≤ n := Nat.le_trans (List.length_filter_le ..) len
  have b (xs : List V) : (xs.flatMap fun x => I.vertices.map (Prod.mk x)).length =
      xs.length*I.vertices.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,
        Nat.add_comm]
  have count : (productRows Prod.mk I.vertices I.vertices).out.length ≤ n*n := by
    rw [(product_eq ..).1,b]
    exact Nat.mul_le_mul hi hi
  have t : (productRows Prod.mk I.vertices I.vertices).work ≤ n*(n*4+4)+1 := by
    rw [(product_eq ..).2]
    exact Nat.add_le_add_right (Nat.mul_le_mul hi (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _)) _
  exact Nat.add_le_add (Nat.add_le_add t (locate_le count (fun e =>
    Nat.add_le_add_right (linked_le hi a e.1 e.2) 12))) (Nat.mul_le_mul_left _ (Nat.succ_le_succ len))

theorem pair_rate_poly {f : Nat → Nat} (p : Poly f) : Poly fun N => pairRate (f N) :=
  let a := (p.times ((p.times (constant 4)).plus (constant 4))).plus (constant 1)
  let b := ((p.times p).times (((link_poly p).plus (constant 12)).plus (constant 4))).plus (constant 1)
  (a.plus b).plus ((constant 32).times (p.plus (constant 1)))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
