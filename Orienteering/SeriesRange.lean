import Orienteering.SeriesGapsAt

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


omit [DecidableEq V] in
theorem near_start (I : Instance V) (x y : V) (o : List V) (v : V)
    (m : v ∈ route x y o) : I.d x v ≤ length I x y o := by
  simp only [route,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at m
  rcases m with rfl | m | rfl
  · rw [I.diag]
    exact Rat.le_trans (I.nonneg ..) (direct_le I ..)
  · have le := shortcut_length I x y (List.singleton_sublist.mpr m)
    have := I.nonneg v y
    rw [length,length] at le
    grind
  exact direct_le I ..

structure WithinStrip (I : Instance V) (a : V) (R : Rat) (x y : V) (o : List V) : Prop where
  once : (route x y o).Nodup
  limited : Strip.Limited I a R (route x y o)
  small : Strip.Small I a R (route x y o)

variable (pw : WithinStrip I a R' x y o)

include pw in
omit [DecidableEq V] in
theorem WithinStrip.zero (nn : 0 ≤ R') : Grid.connectors I a R' x y o = 0 := by
  have eq := (Strip.small_bound nn pw.limited pw.small).1
  rw [Strip.route_fees] at eq
  exact eq

include pw in
theorem WithinStrip.ball (sc : Scaled I R' book) (v : V) (hv : v ∈ route x y o) :
    I.d x v ≤ book.limit := by
  have nn : 0 ≤ R' := by have := sc.pos; grind
  have sz := (Strip.small_bound nn pw.limited pw.small).2
  rw [Strip.route_length] at sz
  have count : (route x y o).length ≤ Grid.size I := Nat.le_succ_of_le
    (nodup_bound _ _ pw.once (fun _ _ => I.complete _))
  have le := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr count)
    (show 0 ≤ 12*R' by grind)
  rw [sc.bound,Accuracy.extent]
  have := near_start I x y o v hv
  grind

structure Assigned (I : Instance V) (a b : V) (book : Book V) (i j : Nat) (x : V) (vs : List V) : Prop where
  start : book.node I a b i = x
  left : i ≤ book.ports.length+1
  right : j ≤ book.ports.length+1
  nested : (book.states I a b).past i ⊆ (book.states I a b).past j
  region : ∀ v ∈ vs, v ∉ (book.states I a b).past i ∧ v ∈ (book.states I a b).past j

def gapMask (I : Instance V) (a b : V) (book : Book V) (i j : Nat) :=
  betweenPorts I (book.states I a b) i j book.limit

variable (ad : Assigned I a b₀ book i₀ i₁ x (route x y o))

include pw ad in
theorem Assigned.kept (sc : Scaled I R' book) (v : V) (m : v ∈ route x y o) :
    gapMask I a b₀ book i₀ i₁ v = true := by
  have e : (book.states I a b₀).vertex i₀ = x := ad.start
  apply decide_eq_true
  rw [e]
  exact ⟨(ad.region v m).1,(ad.region v m).2,pw.ball sc v m⟩


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
