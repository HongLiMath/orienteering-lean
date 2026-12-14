import Orienteering.SeriesPart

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

variable (ok : Ready I a b₀ book γ)


omit [DecidableEq V] in
theorem short_children (sm : Strip.Small I a R' ((ls++[i])++j::rs)) :
    Strip.Small I a R' (ls++[i]) ∧ Grid.fee I a R' i j = 0 ∧ Strip.Small I a R' (j::rs) := by
  induction ls with
  | nil =>
    change (I.d a j - I.d a i ≤ 6*R' ∧ Strip.Small I a R' (j::rs)) at sm
    exact ⟨trivial,if_neg (Rat.not_lt.mpr sm.1),sm.2⟩
  | cons z ls ih =>
    cases ls with
    | nil =>
      change (I.d a i - I.d a z ≤ 6*R' ∧ Strip.Small I a R' (([]++[i])++j::rs)) at sm
      obtain ⟨p,h,q⟩ := ih sm.2
      exact ⟨⟨sm.1,p⟩,h,q⟩
    | cons v ls =>
      simp only [List.cons_append,Strip.Small] at sm
      have rest : Strip.Small I a R' (((v::ls)++[i])++j::rs) := by
        simpa only [List.cons_append] using sm.2
      obtain ⟨p,h,q⟩ := ih rest
      exact ⟨⟨sm.1,p⟩,h,q⟩

def Collected (I : Instance V) [DecidableEq V] (a b : V) (book : Book V) (R ε : Rat)
    (i j : Nat) (vs : List V) :=
  ∃ save k, Portion I a b book R ε i j vs save k ∧
    k ≤ vs.length ∧ 0 ≤ save + (vs.length:Rat)*Grid.unit I R

theorem Collected.join (p : Collected I a b₀ book R' ε i₀ i₁ xs)
    (q : Collected I a b₀ book R' ε i₁ i₂ ys) (nd : (xs++ys).Nodup) :
    Collected I a b₀ book R' ε i₀ i₂ (xs++ys) := by
  obtain ⟨s,k,h,m,w⟩ := p
  obtain ⟨t,l,g,n,v⟩ := q
  refine ⟨_,_,h.concat g nd,?_,?_⟩
  · rw [List.length_append]; omega
  rw [List.length_append,Rat.natCast_add,Rat.add_mul]
  grind

include ok sc in
theorem collected_one (ad : Assigned I a b₀ book i₀ i₁ x [x])
    (edge : Grid.fee I a R' x (book.node I a b₀ i₁) = 0) :
    Collected I a b₀ book R' ε i₀ i₁ [x] := by
  have m := included_single I a b₀ book.ports ad.left ad.right
  have src : (labels I a b₀ book.ports).vertex i₀ = x := ad.start
  rw [src] at m
  refine ⟨_,_,single_portion x ε ad.start (ok.points m) ad.right ad.nested
    (ad.region x (.head _)) edge,by simp,?_⟩
  simpa [Rat.zero_add] using Grid.unit_pos I (by have := sc.pos; grind : 0 ≤ R')

include ok pw ad sc lim in
theorem collected_leaf (nn : 0 ≤ γ) (ord : OrderedAt I a b₀ book i₀ i₁ x y γ)
    (none : ¬ CanSplit I a b₀ book i₀ i₁ x y o γ)
    (room : fieldAllowance I R' γ ≤ ε)
    (edge : Grid.fee I a R' y (book.node I a b₀ i₁) = 0) :
    Collected I a b₀ book R' ε i₀ i₁ (route x y o) := by
  have one : 1 ≤ (route x y o).length := by simp [route]
  refine ⟨_,_,field_leaf pw ad sc lim ok nn ord none room edge,one,?_⟩
  have t := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr one)
    (Grid.unit_pos I (by have := sc.pos; grind : 0 ≤ R'))
  have := Grid.step_nonneg I a x y
  grind


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
