import Orienteering.SeriesFieldMap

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


def InField (I : Instance V) (a b : V) (book : Book V) (i j : Nat) (x y : V) (γ : Rat) :=
  fieldQuery I a x y γ book.limit ((book.states I a b).past i) ((book.states I a b).past j)
    book.mesh (rounds I.vertices.length) i j ∈ book.queries

def localField (I : Instance V) (a b : V) (book : Book V) (i j : Nat) (x y : V) (γ : Rat) :=
  field I a x y γ book.limit ((book.states I a b).past i) ((book.states I a b).past j)

variable (here : InField I a b₀ book i₀ i₁ x y γ)

include sc here in
theorem field_grid (pair : Consecutive book.grid l r) :
    Mix.Grid (localField I a b₀ book i₀ i₁ x y γ) (terminals x y) x l r
      book.mesh book.limit book.times book.tasks :=
  ⟨task_mem (J₀ := localField I a b₀ book i₀ i₁ x y γ) (flags := terminals x y)
    (plan := plainPlan x y) (scheme := bareScheme book.mesh) (layout := plainLayout x y)
    (restore := back x (ball I x book.limit)) (n := 1) (p₀ := rounds I.vertices.length)
    (i₀ := i₀) (i₁ := i₁) (y := y) here,
    pair,by simp [terminals],sc.spec.mesh,sc.spec.cover,ball_bound I x sc.spec.nn⟩

def OrderedAt (I : Instance V) (a b : V) (book : Book V) (i j : Nat) (x y : V) (γ : Rat) :=
  Cuts.InOrder I a γ ((book.states I a b).past i) ((book.states I a b).past j) x y

def FieldBound (I : Instance V) (a b : V) (book : Book V) (i j : Nat) (x y : V)
    (γ : Rat) (o : List V) (ε : Rat) :=
  let J := localField I a b book i j x y γ
  let A := terminals x y
  ∀ l r, Consecutive book.grid l r →
    ∀ rows, Ledger J A l (run J A l).periods (run J A l).last rows →
      ∃ bound, Prune.Path.Control J.d (J.vertices.flatMap rows) x y o [] bound ∧
        plainCharge I x y book.mesh book.mesh bound ≤ ε

omit [DecidableEq V] in
theorem route_ends (x y : V) (o : List V) : Strip.Ends x y (route x y o) :=
  ⟨⟨_,rfl⟩,⟨x::o,rfl⟩⟩

include pw ad sc lim here in
theorem field_component (nn : 0 ≤ γ) (ord : OrderedAt I a b₀ book i₀ i₁ x y γ)
    (ctrl : FieldBound I a b₀ book i₀ i₁ x y γ o ε) :
    Component I a b₀ book ε i₀ i₁ (reward I x y o)
      (referenceAt I a y (book.states I a b₀) i₀ i₁ o) 0 (Grid.step I a x y - Grid.unit I R') := by
  let keep := Cuts.available I a x y γ ((book.states I a b₀).past i₀) ((book.states I a b₀).past i₁)
  have last : y ∈ route x y o := .tail _ (List.mem_append.mpr (.inr (.head _)))
  have all : ∀ v ∈ route x y o, ball I x book.limit v = true :=
    fun v m => decide_eq_true (pw.ball sc v m)
  have seen : ∀ v ∈ route x y o, keep v = true :=
    fun v m => Cuts.available_on nn lim (route_ends ..) v m (ad.region v m)
  have loc := field_located I x y a b₀ book.ports ad.start (pw.ball sc y last)
    (fun _ => Cuts.available_in ord (ad.region x (.head _)) (ad.region y last)) ad.right ad.nested
  have ok (l r : Rat) (pair : Consecutive book.grid l r) :=
    plain_interval (field_grid sc here pair) (y := y) (by simp [terminals])
      sc.spec.positive sc.spec.pp sc.spec.precision (terminals_on x y o) (ctrl l r pair)
  have src : (book.states I a b₀).vertex i₀ = x := ad.start
  have result := local_component (o := o) (save := Grid.step I a x y - Grid.unit I R')
    (book := book) here loc ok
    (by
      rw [src]
      exact (muted_reward (inBall I x book.limit) x y o seen).trans (focused_reward I x y o all))
    (by
      rw [src]
      change length (Cuts.muted (inBall I x book.limit) keep) x y o ≤ length I x y o
      rw [muted_length,inBall,focused_length I x x y o all]
      exact Rat.le_refl)
    (by
      rw [src,plain_fees]
      simp only [plainLayout,Layout.gain,Rat.mul_zero]
      change plainFee I book.mesh book.limit (rounds I.vertices.length) + _ ≤
        0 / 2 + shiftCost (focused I x (ball I x book.limit)) (plainPlan x y) I a x y
      rw [plain_shift I x y a (all y last),Rat.div_def,Rat.zero_mul,Rat.zero_add]
      have := sc.fee_le_unit
      grind)
  dsimp only at result
  rw [src] at result
  exact result


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
