import Orienteering.SeriesSubmit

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

variable {board : DP.Labels V} {offer : Proposal V} {ports : List (Port V)}
    {proposals : List (Proposal V)} {b₀ : V}

variable {Y₀ : Type} {restore : Y₀ → Option V} {source : Column Y₀}
    {initial : DP.Slot Y₀} {raw : DP.Arc Y₀} {commonPrice offset : Rat}

variable [DecidableEq Y₀] {J₀ : Instance Y₀} {u₀ w₀ : Y₀} {tr : List Y₀} {z' : V}
    {plan : Plan Y₀} {layout : Layout Y₀} {flags : Y₀ → Bool} {scheme : Scheme Y₀}


/-- A query is local to one retained metric. Different queries can
use different vertex types. All use the same multiplier list. -/
structure Query (V : Type) where
  task : Job
  plan : Plan task.U
  scheme : Scheme task.U
  layout : Layout task.U
  n : Nat
  precision : Nat
  restore : task.U → Option V
  i : Nat
  j : Nat
  tip : V

def queryOf (J : Instance Y₀) (flags : Y₀ → Bool) (plan : Plan Y₀) (cfg : Scheme Y₀)
    (d : Layout Y₀) (n p₀ : Nat) (restore : Y₀ → Option V) (i j : Nat) (y : V) : Query V :=
  ⟨job J flags,plan,cfg,d,n,p₀,restore,i,j,y⟩

def Query.emit (query : Query V) (js : List Job) (limit η : Rat) (m : Nat) :=
  (@whole query.task.U query.task.eq query.task.data query.task.keep query.plan
    query.scheme η limit m query.n query.precision js query.layout).map
      (submit query.i query.j query.tip query.restore)

structure Book (V : Type) where
  ports : List (Port V)
  fixed : List (Proposal V)
  queries : List (Query V)
  limit : Rat
  mesh : Rat
  times : Nat

def Book.tasks (d : Book V) := d.queries.map Query.task
def Book.grid (d : Book V) := Param.grid d.tasks d.limit d.mesh d.times

def Book.all (d : Book V) :=
  d.fixed ++ d.queries.flatMap fun q => q.emit d.tasks d.limit d.mesh d.times

def Book.network (d : Book V) (I : Instance V) (a b : V) :=
  networkAt I a b d.ports d.all

def Book.states (d : Book V) (I : Instance V) (a b : V) :=
  labels I a b d.ports

def builder (I : Instance V) (generate : V → V → Rat → Book V) : Builder V :=
  fun a b R => (generate a b R).network I a b

theorem builder_valid (I : Instance V) (generate : V → V → Rat → Book V)
    (a b : V) (R : Rat) :
    Program.Valid I a b (builder I generate a b R) ((generate a b R).states I a b) :=
  networkAt_valid ..

variable {book : Book V}

omit [DecidableEq V] in
theorem included
    (m : queryOf J₀ flags plan scheme layout n p₀ restore i₀ i₁ y ∈ book.queries)
    (me : raw ∈ whole J₀ flags plan scheme book.mesh book.limit book.times n p₀ book.tasks layout) :
    submit i₀ i₁ y restore raw ∈ book.all :=
  List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨_,m,List.mem_map.mpr ⟨_,me,rfl⟩⟩))

omit [DecidableEq V] in
theorem task_mem (m : queryOf J₀ flags plan scheme layout n p₀ restore i₀ i₁ y ∈ book.queries) :
    job J₀ flags ∈ book.tasks := List.mem_map.mpr ⟨_,m,rfl⟩

omit [DecidableEq V] in
theorem query_count {qs : List (Query V)} {f : Query V → List (Proposal V)}
    (size : ∀ q ∈ qs, (f q).length ≤ k) : (qs.flatMap f).length ≤ qs.length*k := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := size q (.head _)
    specialize ih (fun _ m => size _ (.tail _ m))
    omega

theorem builder_count (I : Instance V) (book : Book V) (a b : V) (k : Nat)
    (size : ∀ q ∈ book.queries, (q.emit book.tasks book.limit book.mesh book.times).length ≤ k) :
    (book.network I a b).arcs.length ≤ book.fixed.length + book.queries.length*k := by
  refine Nat.le_trans (networkAt_size ..) ?_
  rw [Book.all,List.length_append]
  exact Nat.add_le_add_left (query_count (f := fun q => q.emit book.tasks book.limit book.mesh book.times) size) _

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
