import Orienteering.SeriesUnits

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

variable {book : Book V} {b₀ : V} {save save' ref' fee' quota' : Rat} {o : List V}

open Strip (starts ends along_join)

variable {loS hiS : Strip.State V} {ports : List (Port V)} {extras : List (Proposal V)} {queries : List (Query V)}

variable {args : Draft V}

variable {g : Rat}

namespace Accuracy


theorem div_estimate (N : Nat) (nn : 0 ≤ η) (hs : (times N:Rat)*η = limit) :
    2*((N:Rat)*limit/(rounds N:Rat)) ≤ η := by
  have p : 0 < (rounds N:Rat) := Rat.natCast_lt_natCast.mpr (rounds_pos N)
  have r : 0 ≤ limit := hs ▸ mul_pos (times N) nn
  apply Rat.not_lt.mp
  intro lt
  have a := Rat.mul_lt_mul_of_pos_right lt p
  rw [Rat.mul_assoc 2,Rat.div_mul_cancel (Rat.ne_of_gt p)] at a
  have k : η*(rounds N:Rat) = (2*(N:Rat)+1)*limit := by
    rw [rounds,Rat.natCast_mul,Rat.natCast_add,Rat.natCast_mul,← hs]
    grind
  rw [k] at a
  grind

structure Scaled (I : Instance V) (R : Rat) (book : Book V) : Prop where
  pos : 0 < R
  mesh : book.mesh = stepSize I R
  bound : book.limit = extent I R
  count : book.times = times I.vertices.length

variable (sc : Scaled I R' book)

include sc in
omit [DecidableEq V] in
theorem Scaled.spec : Resolution I book book.mesh (rounds I.vertices.length) := by
  have hp : 0 < book.mesh := sc.mesh ▸ step_pos I sc.pos
  have hn : 0 ≤ book.mesh := by grind
  have eq : (times I.vertices.length:Rat)*book.mesh = book.limit := by
    rw [sc.mesh,sc.bound,cover]
  refine ⟨hn,eq ▸ mul_pos _ hn,?_,hp,rounds_pos _,?_⟩
  · rw [sc.count,eq]; exact Rat.le_refl
  simp only [precision,List.length_nil,show ((0:Nat):Rat) = 0 by rfl,Rat.zero_mul,Rat.add_zero]
  exact div_estimate _ hn eq

include sc in
omit [DecidableEq V] in
theorem Scaled.fee_le_unit : plainFee I book.mesh book.limit (rounds I.vertices.length) ≤ Grid.unit I R' := by
  have low := fee_le I sc.spec.precision
  exact Rat.le_trans low (by rw [sc.mesh]; exact (allocations I sc.pos).1)

include sc in
theorem Scaled.charge (x y : V) (B : Rat) :
    plainCharge I x y book.mesh book.mesh B ≤ 2*B + Grid.unit I R' := by
  have low := charge_le I x y sc.spec.mesh B
  have high : (switch I.vertices.length:Rat)*book.mesh ≤ Grid.unit I R' := by
    rw [sc.mesh]; exact (allocations I sc.pos).2
  grind

end Accuracy


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
