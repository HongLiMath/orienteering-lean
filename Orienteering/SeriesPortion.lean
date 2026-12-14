import Orienteering.SeriesCombine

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


def Book.node (book : Book V) (I : Instance V) (a b : V) (i : Nat) :=
  (book.states I a b).vertex i

omit [DecidableEq V] in
theorem along_cons (g : V → V → Rat) (xs : List V) (u : V) (ys : List V) :
    Strip.along g (xs ++ u::ys) = Strip.along g (xs ++ [u]) + Strip.along g (u::ys) := by
  induction xs with
  | nil => exact (Rat.zero_add _).symm
  | cons x xs ih =>
    cases xs with
    | nil => simp only [List.cons_append,List.nil_append,Strip.along]; grind
    | cons y xs =>
      change g x y + Strip.along g ((y::xs) ++ u::ys) =
        g x y + Strip.along g ((y::xs) ++ [u]) + Strip.along g (u::ys)
      rw [ih,Rat.add_assoc]

omit [DecidableEq V] in
theorem along_last (g : V → V → Rat) (e : ends y xs) (z : V) :
    Strip.along g (xs ++ [z]) = Strip.along g xs + g y z := by
  obtain ⟨p,rfl⟩ := e
  rw [along_join]
  exact Rat.add_zero _

omit [DecidableEq V] in
theorem along_shift (g : V → V → Rat) (xs : List V) (e : starts y ys) (z : V) :
    Strip.along g ((xs ++ ys) ++ [z]) = Strip.along g (xs ++ [y]) + Strip.along g (ys ++ [z]) := by
  obtain ⟨p,rfl⟩ := e
  rw [List.append_assoc,List.cons_append,along_cons]

omit [DecidableEq V] in
theorem along_step (I : Instance V) (a x y : V) (o : List V) :
    Strip.along (Grid.step I a) (route x y o) = length I x y o - (I.d a y - I.d a x) := by
  induction o generalizing x with
  | nil => simp only [route,length,Strip.along,Grid.step,List.nil_append]; grind
  | cons v vs ih =>
    change Grid.step I a x v + Strip.along (Grid.step I a) (route v y vs) = _
    rw [ih,length,Grid.step]
    grind

/-- The last step into state j is charged here. Its destination
belongs to the next nonempty portion, unless j is the sink. -/
def Portion (I : Instance V) [DecidableEq V] (a b : V) (book : Book V) (R ε : Rat)
    (i j : Nat) (vs : List V) (save : Rat) (k : Nat) :=
  let u := book.node I a b i
  let v := book.node I a b j
  starts u vs ∧ Bundle I a b book ε i j (value I vs) (Strip.along (Grid.step I a) (vs ++ [v]))
    (Strip.along (Grid.fee I a R) (vs ++ [v])) save k

theorem Portion.concat (p : Portion I a b₀ book R' ε i₀ i₁ xs save k)
    (q : Portion I a b₀ book R' ε i₁ i₂ ys save' n) (nd : (xs ++ ys).Nodup) :
    Portion I a b₀ book R' ε i₀ i₂ (xs ++ ys) (save+save') (k+n) := by
  constructor
  · obtain ⟨v,eq⟩ := p.1
    exact ⟨v++ys,by rw [eq,List.cons_append]⟩
  rw [Strip.value_append I nd,along_shift _ xs q.1,along_shift _ xs q.1]
  exact p.2.concat q.2

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
