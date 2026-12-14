import Orienteering.SeriesGlobal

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


/-- The layout of an interval disjoint from all windows. We measure its
progress from its own first vertex. -/
def plainGap (x y : V) : Gap.Slot V :=
  ⟨x,y,fun v => decide (v = x),fun v => decide (v = y)⟩

def plainLayout (x y : V) : Layout V := .gap (plainGap x y) (.stop y 0)

def plainPlan (x y : V) : Plan V :=
  ⟨[],[plainGap x y],fun _ => true,1,x,x,y,0,1⟩

def zeroSide (_ : Gap.Slot V) : Rat := 0

theorem plain_ready (I : Instance V) (first : A x = true) (last : A y = true) (q : State V) :
    Prepared I A (plainPlan x y) q (plainLayout x y) 0 zeroSide zeroSide := by
  refine ⟨rfl,rfl,rfl,first,?_,?_,?_,?_,?_⟩
  · intro g m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨first,last⟩
  · rintro ⟨u,v⟩
    exact ⟨[(u,v)],.cons (.nil _),Nat.le_refl _,fun _ _ => rfl,by rw [total,total,Rat.add_zero]; exact Rat.le_refl⟩
  · refine ⟨I.d x,?_,by simp only [plainLayout,plainPlan,Layout.progress,Layout.width]; grind⟩
    intro ds _
    refine ⟨Rat.le_refl,?_,?_,?_,?_,fun _ _ _ m => False.elim (List.not_mem_nil m),by simp [plainPlan]⟩
    · intro u v
      change I.d x v - I.d x u ≤ I.d u v
      have := I.triangle x u v
      grind
    · intro g m
      obtain rfl := List.mem_singleton.mp m
      intro v u w
      simp only [plainGap,decide_eq_true_eq] at u w ⊢
      grind
    · intro g m
      obtain rfl := List.mem_singleton.mp m
      exact .inl ⟨fun _ => decide_eq_true_iff,rfl⟩
    intro g m
    obtain rfl := List.mem_singleton.mp m
    exact .inl ⟨fun _ => decide_eq_true_iff,rfl⟩
  · simp [Layout.possible,plainLayout,Layout.transitions,Layout.groups]
  simp [Layout.possible,plainLayout,Layout.transitions,Layout.groups]

def bareScheme (g : Rat) : Scheme V := ⟨g,fun _ => false,1,4⟩

theorem plain_data (grid : Mix.Grid I A x l r η limit m js) (last : A y = true)
    (gp : 0 < τ) (pp : 0 < p₀) :
    Data I A (plainPlan x y) l r η limit 0 (2*τ) 0 m 1 p₀ js [] (plainLayout x y)
      0 zeroSide zeroSide (fun _ => []) :=
  ⟨grid,Rat.le_refl,pp,by grind,plain_ready I grid.fixed last _,
    by simp [Batch.Disjoint,plainLayout,Layout.groups],
    by simp [plainLayout,Layout.groups],.gap rfl (.stop _ _),
    by simp [plainLayout,Layout.groups],by simp [Batch.applies,plainLayout,Layout.groups]⟩


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
