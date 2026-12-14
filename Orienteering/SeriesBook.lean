import Orienteering.SeriesPortionLink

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


omit [DecidableEq V] in
theorem Book.start (book : Book V) (I : Instance V) (a b : V) :
    book.node I a b 0 = a := by simp [Book.node,Book.states,labels,atPort]

omit [DecidableEq V] in
theorem Book.endAt (book : Book V) (I : Instance V) (a b : V) :
    book.node I a b (book.ports.length+1) = b := by simp [Book.node,Book.states,labels,atPort]

theorem Portion.complete
    (p : Portion I a b₀ book R' ε 0 (book.ports.length+1) (route a b₀ o) save k)
    (nn : 0 ≤ ε) (margin : R'/4 + ε ≤ save) (count : k ≤ 2*n) :
    Decomposition I a b₀ (book.network I a b₀) n o R' := by
  have w := p.2
  have ends := (Strip.route_ends a b₀ o).2
  rw [Book.endAt,along_last _ ends,along_last _ ends,self_step,self_fee,Rat.add_zero,Rat.add_zero,
    along_step,Strip.route_fees,I.diag,show I.d a b₀ - 0 = I.d a b₀ by grind] at w
  obtain ⟨cs,aligned,valid,q,cost,sz⟩ := w
  refine ⟨book.states I a b₀,networkAt_valid ..,book.tasks,book.limit,book.mesh,book.times,
    ε,cs,aligned,valid,q,nn,?_,Nat.le_trans sz count⟩
  unfold Program.reserve excess
  grind

def CoversPath (I : Instance V) [DecidableEq V] (a b : V) (R : Rat) (n : Nat) (o : List V)
    (book : Book V) :=
  ∃ ε save k, 0 ≤ ε ∧ R/4+ε ≤ save ∧ k ≤ 2*n ∧
    Portion I a b book R ε 0 (book.ports.length+1) (route a b o) save k

theorem book_records (I : Instance V) (generate : V → V → Rat → Book V) (n : Nat)
    (h : ∀ a b, a ≠ b → ∀ o, (route a b o).Nodup → ¬ Grid.Forward I a a b o →
      ∀ R, Grid.Maximum I a (Grid.pairs (route a b o)) R →
        CoversPath I a b R n o (generate a b R)) :
    Program.Records I (builder I generate) n := by
  apply records_of_decomposition
  intro a b ne o nd neg R max
  obtain ⟨_,_,_,nn,margin,count,p⟩ := h a b ne o nd neg R max
  exact p.complete nn margin count

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
