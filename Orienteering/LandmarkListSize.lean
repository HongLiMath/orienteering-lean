import Orienteering.LandmarkOffers

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

variable {b : Plan V} {W β : Rat} {L R : Discount.Gap.Slot V → Rat}
  {anchors ys zs : List V} {slot : DP.Slot V} {μ err : Rat}

namespace Restricted
variable {B X C Y : Region V} {J : Region V → Prop} {d : Frame V} {ε : Rat} {u : V}

namespace Series
open Virtual Return
variable {l r limit η τ δ : Rat} {H' H₀ H₁ ds qs : Pairs V} {us ws : V → List (Atom V)} {m n k : Nat} {js : List Job} {rs ls : List V} {hs : List (Pairs V)}


variable {ms : Moves V}

namespace Landmarks
open Discount Discount.Landmark
variable {z₀ : Zone V} {α : Rat}

variable {width budget₀ : Rat} {chosen : Rat → Landmark.Proposal V}


def bound (N M p : Nat) :=
  p*(p*(16*p+6))*cap N + p*tableBound N (4*p) M

theorem length_bound {q₀ : Nat} (lo : 0 ≤ l) (ord : l ≤ r)
    (first : Param.visits units (rowsAt I A l width u v ys n k) ≤ q₀)
    (last : Param.visits units (rowsAt I A r width u v ys n k) ≤ q₀) (b : Plan V)
    (m : Nat) (η budget₀ : Rat) :
    let candidates := listAt I A b l r η width budget₀ u v ys m n k
    candidates.length ≤ bound I.vertices.length m q₀ ∧
      ∀ e ∈ candidates, e.credit ≤ value I (e.emit ++ [b.y]) := by
  let a := (jobAt I A l width u v ys).fixed
  let moves := movesAt I A l r width budget₀ u v ys n k
  have data := (record I a lo).1
  have length : (offers I a b l moves).length ≤ q₀*(q₀*(16*q₀+6))*cap I.vertices.length := by
    exact Nat.le_trans (flat_bound (fun _ _ => (candidates_size data _ _).1))
      (Nat.mul_le_mul_right _ (moves_count first last budget₀))
  obtain ⟨count,sizes⟩ := units_bound _ last
  let endpt := shortAt I A r width budget₀ u v ys
  have sizes' (z) (p : z ∈ rowsAt I A r width u v ys n k) : (endpt z).length ≤ 4*q₀ := by
    have t := short_count I (jobAt I A r width u v ys) budget₀ z
    have := sizes _ p
    unfold endpt shortAt
    omega
  constructor
  · simp only [listAt,bound,List.length_append]
    apply Nat.add_le_add length
    refine Nat.le_trans (flat_bound ?_) (Nat.mul_le_mul_right _ count)
    intro z p
    exact Nat.le_trans (Return.table_size I a (reroute b (endpt z)) lo ord η m).1
      (table_mono (sizes' z p) _ _)
  intro e me
  rcases List.mem_append.mp me with h | h
  · obtain ⟨pair,_,z⟩ := List.mem_flatMap.mp h
    exact (candidates_size data (reroute b pair.1) pair.2).2 _ z
  obtain ⟨z,_,h⟩ := List.mem_flatMap.mp h
  exact (Return.table_size I a (reroute b (endpt z)) lo ord η m).2 _ h

open Poly

theorem list_poly {M : Nat → Nat} (hm : Poly M) (n k : Nat) :
    Poly fun N => bound N (M N) (allBound n k N) := by
  have h := all_poly n k
  have blocks : Poly blockBound := (((constant 3).times input).plus (constant 1)).times input
  have expansion : Poly expansionBound := blocks.times (blocks.times input)
  have caps : Poly cap := blocks.times (input.plus (input.times ((constant 2).times input)))
  have p := (constant 4).times h
  have t := hm.times ((p.plus ((constant 6).times input)).times input)
  have tables := ((expansion.plus (blocks.times t)).plus expansion).plus expansion
  have count := h.times (h.times (((constant 16).times h).plus (constant 6)))
  exact (count.times caps).plus (h.times tables)

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
