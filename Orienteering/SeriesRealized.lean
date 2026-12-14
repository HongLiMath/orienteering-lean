import Orienteering.SeriesSelection
import Orienteering.RoutedPiece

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

open Discount
variable {ms ns : Moves V} {a h w' : V} {e : V × V} {D₀ D₁ κ : Rat}
  {z₀ : Zone V} {ts ps₀ : List (Trip V)} {j₀ : Group V} {old new : Pairs V}

variable {e₀ : Trip V} {α : Rat} {P : Pairs V → Prop}

variable {bs₀ cs : List (Discount.Block V)} {c₀ : Discount.Block V} {jobs : List (Group V)}
  {sol alt : Group V → List (Trip V)} {walks : Group V → Pairs V} {p₀ : Nat}

variable {amount : Group V → Rat} {other : List (Group V)} {rng : Group V → V}

variable {gs₀ : List (Gap.Slot V)} {x₀ y₀ : V} {devs links : Pairs V} {R₀ ρ : Rat}

variable {d₀ : Layout V} {g₀ : Gap.Slot V}

namespace Loops
open Classical
variable {K U₀ : Pairs V} {φ : Pairs V → Rat} {limit₀ excess₀ : Rat} {z₁ : Trip V} {rings : List (Trip V)}

variable {oldLoops newLoops : List (Trip V)} {leftZone rightZone : Region V}
    {oldCost newCost : Rat}
variable (c : Data I A b l r η limit t κ α m n p₀ js anchors d₀ β L R walks)

open Discount.Reserve
variable {cfg : Scheme V} {ceiling : Rat} {points : List V} {radius rad : Rat}
  {p' : V → Bool} {res : Rat}

variable {cash goal leftCash rightCash leftGoal rightGoal : Rat}

variable {v₀ v₁ : Choice V}

variable {grid₀ : List Rat} {endPrice : Rat} {col : Column V} {cols : List (Column V)}
  {lines : List (DP.Arc V)} {pick : Rat → DP.Arc V} {quota : Rat}

open Program
variable {q₀ ref fee R' : Rat} {a₀ a₁ : DP.Arc V} {N₀ : Network V} {i₀ i₁ i₂ : Nat}
  {proofs : List (Line V)} {ds₀ : List (DP.Arc V)}


/- After selecting actual walks, the remaining charge of a walk is
its cost minus twice the reference excess. This is signed. The sum
will be bounded independently by choose_stage, before these records
are used. No window is routed a second time. -/
def netWindow (L gain cost : Rat) : Prune.Window :=
  ⟨L,gain,0,0,0,cost-2*(L-gain),0⟩

def realized (e : DP.Arc V) (quota ref : Rat) : Program.Line V :=
  ⟨⟨quota,e.cost,e,e,[e]⟩,ref,0,0,e.cost-2*ref⟩

/- A certificate at price zero for a path that is already complete.
An optional following connector is charged twice in the network
and once in the reference excess. Its terms cancel. The price
charged to the path is its length plus its projection gain,
which is nonnegative by the triangle inequality. -/
omit [DecidableEq V] in
theorem net_record (I : Instance V) (x y a : V) (o p : List V) (linkCost : Rat)
    (e : DP.Arc V) (F : Region V) (credit : e.credit = rewardSet I F)
    (cost : e.cost = length I x y p + I.d a x - I.d a y + 2*linkCost) :
    Ordinary I (Strip.singletons F) (Strip.noEdges V) F (vertices x y o) 0
      (netWindow (length I x y o) (I.d a y - I.d a x - linkCost) e.cost)
      (Strip.prices V (length I x y o) (length I x y p + (I.d a y - I.d a x))) e := by
  refine ⟨?_,?_,Strip.allocation I _ _,Strip.first_visit _ _,?_,?_,Rat.le_refl,?_,?_,
    Strip.computed I x y o,?_,?_,credit,?_,?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ no
    exact False.elim no
  · rintro D _ ⟨u,v,c⟩
    exact c.1.2.2.2.2.elim
  · intro t m; exact (List.not_mem_nil m).elim
  · exact (Strip.zero_price I _).symm
  · simp only [Strip.prices,Prune.integral,total]; grind
  · simp only [Strip.prices,Prune.integral,total]; grind
  · simp only [Strip.prices,total,Rat.mul_zero]
    exact Strip.endpoints_zero I x y o
  · simp only [Strip.prices,netWindow]; grind
  · simp only [Strip.prices,netWindow]; grind
  refine ⟨a,0,[],by simp,rfl,?_,?_⟩
  · simp only [netWindow,Transport.reversed,total]; grind
  simp only [Strip.prices,netWindow,Transport.distance,total]
  grind

theorem realized_ok (I : Instance V) (x y a : V) (o p : List V) (linkCost : Rat)
    (e : DP.Arc V) (F : Region V) (credit : e.credit = rewardSet I F)
    (cost : e.cost = length I x y p + I.d a x - I.d a y + 2*linkCost) :
    Verified I 0 0 (realized e (reward I x y o)
      (length I x y o - (I.d a y - I.d a x - linkCost))) := by
  let d := realized e (reward I x y o) (length I x y o - (I.d a y - I.d a x - linkCost))
  have lhs : OrdinaryChoice I 0 d e := by
    refine ⟨.head _,_,_,_,_,_,_,net_record I x y a o p linkCost e F credit cost,
      Strip.actual I x y o,rfl,rfl,?_⟩
    simp only [Strip.prices,netWindow,d,realized]
    grind
  exact .interval rfl (by simp only [realized]; grind) lhs lhs (.down Rat.le_refl)

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
