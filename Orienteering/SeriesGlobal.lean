import Orienteering.SeriesAssemble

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


def fromDraft (I : Instance V) (generate : V → V → Rat → Draft V) : Builder V :=
  builder I (fun a b R => (generate a b R).makeBook I a b)

def HasStrips (I : Instance V) [DecidableEq V] (generate : V → V → Rat → Draft V) :=
  ∀ a b, a ≠ b → ∀ R ∈ Grid.radii I, 0 < R →
    ∃ ε, 0 ≤ ε ∧ StripsCovered I a b (generate a b R) R ε

variable {generate : V → V → Rat → Draft V}

theorem strip_records (h : HasStrips I generate) :
    Program.Records I (fromDraft I generate) (Grid.size I) := by
  apply book_records
  intro a b ne o nd _ R radius
  obtain ⟨mem,pos⟩ := Grid.Maximum.guessed I radius
  obtain ⟨ε,nn,hs⟩ := h a b ne R mem pos
  have ed : Strip.Ends (Strip.loc a b .start) (Strip.loc a b .finish) (route a b o) :=
    Strip.route_ends a b o
  have sub : Strip.past I a .start ⊆ Strip.past I a .finish := List.nil_subset _
  have inside : Strip.Inside I a .start .finish (route a b o) :=
    fun z _ => ⟨List.not_mem_nil,I.complete z⟩
  obtain ⟨save,k,p,count,_,win⟩ := assemble_strips hs pos ed nd radius.bound sub inside
  have len : (route a b o).length ≤ Grid.size I := Nat.le_succ_of_le
    (nodup_bound _ _ nd (fun _ _ => I.complete _))
  refine ⟨ε,save,k,nn,?_,by omega,?_⟩
  · have ge := win radius.hit
    have le := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr len) (Grid.unit_pos I (by grind : 0 ≤ R))
    grind
  · rw [port_finish] at p
    exact p

theorem strip_performance (metric : ∀ x y, x ≠ y → 0 < I.d x y)
    (h : HasStrips I generate) (s t : V) (B : Rat) (hB : I.d s t ≤ B) :
    length I s t (Program.solve I (fromDraft I generate) (Grid.size I) s t B) ≤ B ∧
    optimum I s t B ≤ 2 * reward I s t (Program.solve I (fromDraft I generate) (Grid.size I) s t B) :=
  main_of_records I _ _ metric (Nat.le_refl _) (strip_records h) s t B hB


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
