import Orienteering.BandAxisReturnTable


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


/-- One size bound for each of the histories at a neighboring pair of
multipliers. Only the lengths of the supplied paths enter this estimate. -/
def forestRoom (N h k : Nat) := N+h+k+3*N+3*N+(3*N+1)*N+1

omit [DecidableEq V] in
theorem room_for_table (cb : PlanSize b h) (path : es.length ≤ k)
    (a : r₀.periods.length ≤ 3*I.vertices.length)
    (d : s₀.periods.length ≤ 3*I.vertices.length) :
    TableSize I (reroute b es) r₀ s₀ (forestRoom I.vertices.length h k) ∧
    ForestSize I b r₀.periods (forestRoom I.vertices.length h k) ∧
    k+r₀.periods.length ≤ forestRoom I.vertices.length h k := by
  have f := Nat.mul_le_mul_right I.vertices.length (Nat.add_le_add_right a 1)
  have g := Nat.mul_le_mul_right I.vertices.length (Nat.add_le_add_right d 1)
  have p := cb.paths
  unfold forestRoom
  have old : ForestSize I b r₀.periods
      (I.vertices.length+h+k+3*I.vertices.length+3*I.vertices.length+
        (3*I.vertices.length+1)*I.vertices.length+1) := by
    refine ⟨by omega,cb.lift (by omega),by omega,by omega⟩
  have left := old.rerouted (es := es) (by omega)
  refine ⟨⟨left,⟨left.vertices,left.plan,?_,?_⟩,?_,?_,?_,?_⟩,old,?_⟩ <;>
    (try simp only [reroute]) <;> omega

theorem forest_room_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly fun N => forestRoom N (f N) (g N) :=
  let a := (constant 3).times input
  (((((input.plus p).plus q).plus a).plus a).plus
    ((a.plus (constant 1)).times input)).plus (constant 1)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
