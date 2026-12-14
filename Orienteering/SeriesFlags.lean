import Orienteering.SeriesFieldGrid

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

open Accuracy (Scaled stepSize extent times rounds)

variable {γ : Rat} {lo hi : List V} {J₀ : Instance V} {mask : V → Bool}

variable (pw : WithinStrip I a R' x y o) (ad : Assigned I a b₀ book i₀ i₁ x (route x y o))
    (sc : Scaled I R' book) (lim : Strip.Limited I a γ (route x y o))


/-- The first job determines the cuts. The second supplies a uniform
multiplier ceiling for every choice of the two states. -/
def coreJobs (I : Instance V) (a x y : V) (γ limit : Rat) :=
  [job (core I a x y γ limit) (terminals x y),job I (fun _ => false)]

def flagsFor (I : Instance V) (a x y : V) (γ limit η : Rat) (m : Nat) :=
  Cuts.catalog (core I a x y γ limit) (terminals x y)
    (coreJobs I a x y γ limit) limit η m

def Bounded (I : Instance V) (book : Book V) :=
  top book.limit book.tasks ≤ Growth.upper I book.limit

def CanSplit (I : Instance V) (a b : V) (book : Book V) (i j : Nat)
    (x y : V) (o : List V) (γ : Rat) :=
  Cuts.Spaced (localField I a b book i j x y γ) x y (50*γ) o
    (flagsFor I a x y γ book.limit book.mesh book.times)

def fieldAllowance (I : Instance V) (R γ : Rat) := 1200*γ + 3*Grid.unit I R

include sc in
omit [DecidableEq V] in
theorem price_small : Param.error I.vertices.length book.mesh ≤ Grid.unit I R' := by
  have le (N : Nat) : Accuracy.price N ≤ Accuracy.switch N := by
    unfold Accuracy.switch
    omega
  rw [Accuracy.price_eq,sc.mesh]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (le I.vertices.length)) (sc.mesh ▸ sc.spec.mesh))
    (Accuracy.allocations I sc.pos).2

include pw sc in
theorem field_bound (here : InField I a b₀ book i₀ i₁ x y γ)
    (nn : 0 ≤ γ) (cap : Bounded I book)
    (none : ¬ CanSplit I a b₀ book i₀ i₁ x y o γ)
    (room : fieldAllowance I R' γ ≤ ε) :
    FieldBound I a b₀ book i₀ i₁ x y γ o ε := by
  intro l r pair rows lg
  let js := coreJobs I a x y γ book.limit
  have grid := field_grid sc here pair
  have small := local_gap grid.here grid.pair
  have high : l ≤ top book.limit js :=
    Rat.le_trans small.order (Rat.le_trans small.highBound
      (Rat.le_trans cap (top_bound book.limit (j := job I (fun _ => false)) (.tail _ (.head _)))))
  have last := pw.ball sc y (.tail _ (List.mem_append.mpr (.inr (.head _))))
  have near := near_field a ((book.states I a b₀).past i₀)
    ((book.states I a b₀).past i₁) nn sc.spec.nn last
  have member : job (Cuts.muted (localField I a b₀ book i₀ i₁ x y γ)
      (Cuts.eraseAtEnds I a x y γ ((book.states I a b₀).past i₀) ((book.states I a b₀).past i₁)))
      (terminals x y) ∈ js := by
    rw [localField,field_core]
    exact .head _
  have choice := Cuts.spaced_split grid.fixed (by simp [terminals]) small.low
    (by grind : 0 ≤ 50*γ) near lg member high sc.spec.mesh grid.reach o
  rw [field_core] at choice
  rcases choice with cut | ctrl
  · exact False.elim (none cut)
  refine ⟨_,ctrl,?_⟩
  change plainCharge I x y book.mesh book.mesh (12*(50*γ) + Param.error I.vertices.length book.mesh) ≤ _
  apply Rat.le_trans (sc.charge ..)
  unfold fieldAllowance at room
  have := price_small sc
  grind


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
