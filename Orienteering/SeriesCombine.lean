import Orienteering.SeriesComponent
import Orienteering.JoinStrips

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


theorem Aligned.concat {more : List (Column V)}
    (f : Aligned I a N₀ i₀ i₁ cols ref fee) (g : Aligned I a N₀ i₁ i₂ more ref' fee') :
    Aligned I a N₀ i₀ i₂ (cols ++ more) (ref+ref') (fee+fee') := by
  induction f with
  | nil => simpa only [List.nil_append,Rat.zero_add] using g
  | cons u _ ih =>
    rw [List.cons_append,Rat.add_assoc,Rat.add_assoc]
    exact .cons u (ih g)

def Bundle (I : Instance V) [DecidableEq V] (a b : V) (book : Book V) (ε : Rat)
    (i j : Nat) (quota ref fee save : Rat) (k : Nat) :=
  ∃ cs : List (Column V),
    Aligned I a (book.network I a b) i j cs ref fee ∧
    (∀ c ∈ cs, Coherent book.grid (top book.limit book.tasks) ε c) ∧
    total Column.target cs = quota ∧
    total Column.base cs + save ≤ 2*ref - fee ∧ cs.length ≤ k

theorem Component.one (h : Component I a b₀ book ε i₀ i₁ quota ref fee save) :
    Bundle I a b₀ book ε i₀ i₁ quota ref fee save 1 := by
  obtain ⟨c,coh,eq,cost,ad⟩ := h
  refine ⟨[c],?_,by simpa using coh,?_,?_,Nat.le_refl _⟩
  · have full := Aligned.cons ad (Aligned.nil i₁)
    simpa only [Rat.add_zero] using full
  · rw [total,total,Rat.add_zero,eq]
  rw [total,total,Rat.add_zero]
  exact cost

theorem Bundle.concat (f : Bundle I a b₀ book ε i₀ i₁ quota ref fee save k)
    (g : Bundle I a b₀ book ε i₁ i₂ quota' ref' fee' save' n) :
    Bundle I a b₀ book ε i₀ i₂ (quota+quota') (ref+ref') (fee+fee') (save+save') (k+n) := by
  obtain ⟨cs,u,p,eq,le,sz⟩ := f
  obtain ⟨ds,v,q,eq',le',sz'⟩ := g
  refine ⟨cs++ds,u.concat v,fun _ m => (List.mem_append.mp m).elim (p _) (q _),?_,?_,?_⟩
  · rw [total_append,eq,eq']
  · rw [total_append]; grind
  rw [List.length_append]
  exact Nat.add_le_add sz sz'

theorem Bundle.weaken (u : Bundle I a b₀ book ε i₀ i₁ quota ref fee save k)
    (le : save' ≤ save) (sz : k ≤ n) :
    Bundle I a b₀ book ε i₀ i₁ quota ref fee save' n := by
  obtain ⟨cs,f,p,eq,bound,s⟩ := u
  exact ⟨cs,f,p,eq,by grind,Nat.le_trans s sz⟩

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
