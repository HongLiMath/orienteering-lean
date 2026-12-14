import Orienteering.BandAxisQueryRows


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

variable {entries : List (Request V)} {req : Request V} {steps : List (Rat × Rat)}
    {ports : List (Port V)} {draft : Draft V} {offers : List (Proposal V)}


def dispatch (c : Parameters) (entries : List (Request V)) (limit η : Rat)
    (m : Nat) (steps : List (Rat × Rat)) :=
  collect (fun u : Request V => sendRows c u.asQuery limit η m steps) entries

theorem dispatch_eq (c : Parameters) (eq : entries.map Request.asQuery = book.queries) :
    (dispatch c entries book.limit book.mesh book.times (neighbors book.grid)).out =
      emitted book := by
  simp only [dispatch,collect_out,Book.grid,send_rows_eq,emitted]
  rw [← eq,List.flatMap_map]

theorem dispatch_le (c : Parameters) (I : Instance V) (a b : V) (g ρ : Rat) (nn : 0 ≤ β)
    (eq : entries.map Request.asQuery = (build c I a b g β ρ nn).queries)
    (num : (neighbors (build c I a b g β ρ nn).grid).length ≤ gridCount (order c I.vertices.length)) :
    let z := build c I a b g β ρ nn
    Fits (dispatch c entries z.limit z.mesh z.times (neighbors z.grid))
      (repeated (bookBound c I.vertices.length) (sendRate c I.vertices.length)) := by
  intro z
  have k := (book_size c I a b g ρ nn).2.1
  rw [← eq,List.length_map] at k
  refine fits_collect k (fun p mp => ?_)
  have h : p.asQuery ∈ z.queries := by rw [show z.queries = _ from eq.symm]; exact List.mem_map_of_mem mp
  exact send_rows_le (shape c I a b g ρ nn h) rfl (query_depth c I a b g ρ nn h)
    (js := z.tasks) (limit := z.limit) (η := z.mesh) num

def proposalsAt (c : Parameters) (I : Instance V) (a b : V) (g : Rat) (nn : 0 ≤ β)
    (ports : List (Port V)) :=
  let n := I.vertices.length
  let x := priceAt c I a b g nn ports
  let z := dispatch c x.out.1 (ceiling c n g) (spacingAt c n g) (countAt c n) x.out.2
  charged (x.work+32*(n+1)) z

def proposalsCost (c : Parameters) (N : Nat) :=
  setupPrices c N+32*(N+1)+repeated (bookBound c N) (sendRate c N)+4

set_option maxHeartbeats 360000 in
theorem proposals_spec (c : Parameters) (I : Instance V) (a b : V) (g ρ : Rat) (nn : 0 ≤ β) :
    let z := build c I a b g β ρ nn
    let t := proposalsAt c I a b g nn z.ports
    t.out = emitted z ∧ Fits t (proposalsCost c I.vertices.length) := by
  intro z t
  have h := priceAt_spec c I a b g ρ nn
  have num := h.2.2.1
  rw [h.2.1] at num
  unfold t proposalsAt
  dsimp only
  rw [h.2.1]
  exact ⟨dispatch_eq c (book := z) h.1,charge_le (Nat.add_le_add_right h.2.2.2 _)
    (dispatch_le c I a b g ρ nn h.1 num)⟩

theorem proposals_poly (c : Parameters) : Poly (proposalsCost c) :=
  let a := repeated_poly (bookBound_poly c) (send_rate_poly c)
  (((setup_poly c).plus ((constant 32).times Poly.succ)).plus a).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
