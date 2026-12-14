import Orienteering.BandAxisTableRoom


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

open Virtual
variable {flags levels : List (V → Bool)} {predicate : V → Bool}
  {r₀ : Growth.Record V} {f₀ f' : Wood V} {pair₀ : Pairs V × Pairs V}



variable {s₀ : Growth.Record V} {f₂ : Wood V} {g₁ : List (Frame V)}


/-- Both changes use the same left growth history. In particular,
the return table starts from the final paths of the change list. -/
def makeMenu (I : Instance V) (A : V → Bool) (b : Completion.Plan V) (l r η : Rat)
    (j m : Nat) (ms : Moves V) (es : Pairs V) :=
  let a := Meter.evaluate I A l
  let d := Meter.evaluate I A r
  let p := changeRows I b a.out j ms
  let q := returnRows I (reroute b es) a.out d.out j η m
  charged (a.work+d.work+6) (joinRows p q)

theorem menu_eq (I : Instance V) (A : V → Bool) (b : Completion.Plan V) (l r η : Rat)
    (j m : Nat) (ms : Moves V) (es : Pairs V) :
    (makeMenu I A b l r η j m ms es).out = Series.menu I A b l r η m ms es := by
  simp only [makeMenu,charged,joinRows,Meter.evaluate_eq,change_rows_eq,return_rows_eq,Series.menu]

def menuRate (N h k M j m : Nat) :=
  let n := forestRoom N h k
  Meter.limit N+Meter.limit N+6+appendCost (changeRowsRate M n j) (returnRate n j m)+4

theorem menu_le (I : Instance V) (A : V → Bool) (lo : 0 ≤ l) (hi : 0 ≤ r)
    (cb : PlanSize b h) (steps : ms.length ≤ M) (moves : Payload.Bounded ms k)
    (last : es.length ≤ k) (η : Rat) (j m : Nat) :
    Fits (makeMenu I A b l r η j m ms es) (menuRate I.vertices.length h k M j m) := by
  have w := room_for_table cb last (Growth.length_bound I A lo) (Growth.length_bound I A hi)
  have a := change_rows_le w.2.1 w.2.2 moves steps j
  have d := return_rows_le w.1 j η m
  simp only [makeMenu,Meter.evaluate_eq]
  exact charge_le (Nat.add_le_add_right (Nat.add_le_add (Meter.evaluate_bound I A lo)
    (Meter.evaluate_bound I A hi)) 6) (join_le a d)

theorem menu_rate_poly {f g u v w : Nat → Nat} (p : Poly f) (q : Poly g) (c : Poly u)
    (d : Poly v) (e : Poly w) :
    Poly fun N => menuRate N (f N) (g N) (u N) (v N) (w N) :=
  let a := forest_room_poly p q
  let t := append_poly (change_rows_poly c a d) (return_rate_poly a d e)
  (((Meter.limit_poly.plus Meter.limit_poly).plus (constant 6)).plus t).plus (constant 4)

theorem end_room (I : Instance V) (A : V → Bool) (lo : 0 ≤ l) (cb : PlanSize b h)
    (last : es.length ≤ k) (j : Nat) :
    Fits (ordinaryOffers I A (reroute b es) l j)
      (ordinaryCost I.vertices.length (forestRoom I.vertices.length h k) j) :=
  ordinary_le lo (room_for_table cb last (Growth.length_bound I A lo)
    (Growth.length_bound I A lo)).1.left j

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
