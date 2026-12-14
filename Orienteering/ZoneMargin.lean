import Orienteering.CoverPrices
import Orienteering.BlockCover

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}

namespace Batch
variable {p : Nat} {D : Rat} {jobs : List (Group V)} {j k : Group V}
  {walks : Group V → List (V × V)} {sol : Group V → List (Trip V)}


variable {Z : List V} {ρ t : Rat}

structure Margin (I : Instance V) (jobs : List (Group V)) (walks : Group V → List (V × V))
    (Z : List V) (ρ : Rat) : Prop where
  terminals : ∀ j ∈ jobs, ∀ e ∈ j.qs, e.1 ∈ Z ∧ e.2 ∈ Z
  vet : ∀ j ∈ jobs, ∀ v, v ∉ Z → j.zone.vet v
  near : ∀ j ∈ jobs, ∀ u v, I.d u v < ρ → j.zone.near u v
  room : ∀ j ∈ jobs, ∀ e ∈ walks j, ∀ x, x = e.1 ∨ x = e.2 →
    ∀ y, I.d x y < ρ → j.zone.allowed y

def pin (Z : List V) (b : Block V) := Z.any b.mask
def exceptions (I : Instance V) (fs : List (Frame V)) (jobs : List (Group V))
    (walks : Group V → List (V × V)) (Z : List V) :=
  (increments fs).filter fun b =>
    (jobs.any (excluded I walks b) && !pin Z b) && decide (0 < b.weight)

structure Large (I : Instance V) (fs : List (Frame V)) (jobs : List (Group V))
    (walks : Group V → List (V × V)) (Z : List V) (ρ : Rat) (b : Block V) : Prop where
  listed : b ∈ increments fs
  pos : 0 < b.weight
  avoids : ∀ v ∈ Z, ¬ b.mask v
  cross : ∃ j ∈ jobs, ∃ e ∈ walks j, b.mask e.1 ≠ b.mask e.2
  wide : ∃ u v, b.mask u ∧ b.mask v ∧ ρ ≤ I.d u v

theorem Margin.wide (h : Margin I jobs walks Z ρ) (m : b ∈ exceptions I fs jobs walks Z) :
    Large I fs jobs walks Z ρ b := by
  obtain ⟨mb,k⟩ := List.mem_filter.mp m
  obtain ⟨⟨someBad,no⟩,pos⟩ := show
      (excludedAt I jobs walks b ∧ ¬pin Z b) ∧ 0 < b.weight from by
    simpa [excludedAt] using k
  have away : ∀ v ∈ Z, ¬b.mask v := fun v mv yes => no (List.any_eq_true.mpr ⟨v,mv,yes⟩)
  obtain ⟨j,mj,test⟩ := List.any_eq_true.mp someBad
  obtain ⟨used,notOk⟩ := show 0 < load b (walks j) ∧ ¬acceptsPrice I j b from by
    simpa [excluded] using test
  obtain ⟨e,me,neq⟩ := actual_crossing used
  refine ⟨mb,pos,away,⟨j,mj,e,me,neq⟩,?_⟩
  apply Classical.byContradiction
  intro small
  have close (u v : V) (mu : b.mask u) (mv : b.mask v) : I.d u v < ρ :=
    Rat.not_le.mp (fun bad => small ⟨u,v,mu,mv,bad⟩)
  have anchor : ∃ x, (x = e.1 ∨ x = e.2) ∧ b.mask x := by
    cases a : b.mask e.1 with
    | true => exact ⟨e.1,.inl rfl,a⟩
    | false => exact ⟨e.2,.inr rfl,by grind⟩
  obtain ⟨u,atEnd,mu⟩ := anchor
  apply notOk
  refine (Bool.and_eq_true ..).mpr ⟨Zone.accepts_iff.mpr ?_,free_iff.mpr ?_⟩
  · intro v mv
    exact ⟨h.room j mj e me u atEnd v (close _ _ mu mv),
      h.vet j mj v (fun k => away v k mv),fun y my => h.near j mj v y (close _ _ mv my)⟩
  intro a ma
  obtain ⟨l,r⟩ := h.terminals j mj a ma
  exact ⟨away _ l,away _ r⟩


end Batch

end Orienteering.Discount
