import Orienteering.SeriesPortion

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
theorem self_step (I : Instance V) (a x : V) :
    Grid.step I a x x = 0 := by rw [Grid.step,I.diag]; grind

omit [DecidableEq V] in
theorem self_fee (I : Instance V) (a x : V) (R : Rat) :
    Grid.fee I a R x x = 0 := by unfold Grid.fee; split <;> simp only [self_step]

theorem short_portion
    (h : Component I a b₀ book ε i₀ i₁ (reward I (book.node I a b₀ i₀) y o)
      (referenceAt I a y (book.states I a b₀) i₀ i₁ o) 0 save)
    (short : Grid.connectors I a R' (book.node I a b₀ i₀) y o = 0)
    (edge : Grid.fee I a R' y (book.node I a b₀ i₁) = 0) :
    Portion I a b₀ book R' ε i₀ i₁ (route (book.node I a b₀ i₀) y o) save 1 := by
  refine ⟨⟨_,rfl⟩,?_⟩
  have k := (Strip.route_ends (book.node I a b₀ i₀) y o).2
  rw [along_last _ k,along_last _ k,along_step,Strip.route_fees,short,edge,Rat.zero_add]
  have eq : length I (book.node I a b₀ i₀) y o - (I.d a y - I.d a (book.node I a b₀ i₀)) +
      Grid.step I a y (book.node I a b₀ i₁) = referenceAt I a y (book.states I a b₀) i₀ i₁ o := by
    unfold referenceAt stepAfter Book.node
    grind
  rw [eq]
  exact h.one

theorem fixed_link (offer : (⟨i₀,i₁,.link⟩ : Proposal V) ∈ book.fixed)
    (size : i₁ ≤ book.ports.length+1)
    (sub : (book.states I a b₀).past i₀ ⊆ (book.states I a b₀).past i₁) (ε : Rat) :
    let h := Grid.step I a (book.node I a b₀ i₀) (book.node I a b₀ i₁)
    Component I a b₀ book ε i₀ i₁ 0 h h 0 := by
  let z : Proposal V := ⟨i₀,i₁,.link⟩
  let e := emitAt I a (book.states I a b₀) z
  have inside : z ∈ book.all := List.mem_append.mpr (.inl offer)
  have mem : e ∈ (book.network I a b₀).arcs :=
    in_networkAt inside (acceptable.mpr ⟨size,sub⟩)
  refine ⟨_,constant_column e book.grid (top book.limit book.tasks) ε (grid_price book.tasks book.limit book.mesh book.times),rfl,?_,?_⟩
  · change e.cost + 0 ≤ 2*e.cost - e.cost
    grind
  intro w m
  obtain rfl := List.mem_singleton.mp m
  exact ⟨_,mem,rfl,rfl,Rat.le_refl,Rat.le_refl,.link⟩

theorem Portion.link (p : Portion I a b₀ book R' ε i₀ i₁ xs save k)
    (endAt : ends (book.node I a b₀ i₁) xs)
    (big : 6*R' < I.d a (book.node I a b₀ i₂) - I.d a (book.node I a b₀ i₁))
    (offer : (⟨i₁,i₂,.link⟩ : Proposal V) ∈ book.fixed)
    (size : i₂ ≤ book.ports.length+1)
    (sub : (book.states I a b₀).past i₁ ⊆ (book.states I a b₀).past i₂) :
    Portion I a b₀ book R' ε i₀ i₂ xs save (k+1) := by
  have w := p.2.concat (fixed_link offer size sub ε).one
  rw [along_last _ endAt,along_last _ endAt,self_step,self_fee,Rat.add_zero,
    Rat.add_zero,Rat.add_zero,Rat.add_zero] at w
  refine ⟨p.1,?_⟩
  rw [along_last _ endAt,along_last _ endAt,Grid.fee,if_pos big]
  exact w

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
