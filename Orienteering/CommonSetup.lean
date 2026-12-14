import Orienteering.CommonExtras

namespace Orienteering.Growth.Param

open DP Prune Prune.Path Classical
noncomputable section
variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {s : State V} {A : V → Bool} {lam : Rat} {fs : List (Frame V)}
  {M S F : Region V} {x y v : V} {xs ys : List V} {es : Pairs V}
  {rows : V → List (Atom V)}

variable {l r η limit ε : Rat} {gs : List (Frame V)} {q : State V}
  {us ws : V → List (Atom V)} {D B X : Region V} {m : Nat} {js : List Job}
  {H K : Region V → Prop}

variable {ps qs : List (V → Bool)} {p : V → Bool} {a : V} {i j : Nat}

/-- A family of additional rules certified at the earlier multiplier. -/
structure Addition (I : Instance V) (A : V → Bool) (l r η : Rat) (fs : List (Frame V))
    (s : State V) (us : V → List (Atom V)) (ps : List (V → Bool)) : Prop where
  history : History I A r fs s
  ledger : Ledger I A r fs s us
  whole : Connected (graph fs) full full
  mesh : 0 ≤ η
  order : l ≤ r
  cap : ∀ z, A z = false → total Atom.price (us z) ≤ l * I.w z + η
  extra : ∀ p ∈ ps, Extra I A fs s us l η (charge I.vertices.length η) (accepts p)

namespace Addition
variable (u : Addition I A l r η fs s us ps)

def Masks (fs : List (Frame V)) (ps : List (V → Bool)) (D : Region V) :=
  Rule fs D ∨ ∃ p ∈ ps, D = accepts p

include u in
theorem member (d : Masks fs ps D) : Block fs s D := by
  rcases d with b | ⟨p,m,rfl⟩
  · exact u.history.hierarchy.member b
  exact (u.extra p m).block

def hierarchy (u : Addition I A l r η fs s us ps) :=
  changeRules u.history.hierarchy (Masks fs ps) (fun _ d => u.member d)

theorem lists : Wood.Lists u.hierarchy (blockList I fs s) (candidates fs ++ ps) := by
  refine ⟨(blockList_ok u.history).1,?_⟩
  intro D
  change Masks fs ps D ↔ _
  rw [Masks,rules_iff]
  simp only [List.mem_append]
  grind

theorem safe (fixed : A x = true) : Safe u.hierarchy x := by
  rintro D (d | ⟨p,m,rfl⟩)
  · exact u.history.safe fixed d
  intro hit
  exact Bool.noConfusion (fixed.symm.trans ((u.extra p m).finite x hit))

include u in
theorem restrict (sub : qs ⊆ ps) : Addition I A l r η fs s us qs :=
  { u with extra := fun p m => u.extra p (sub m) }

theorem allocation (incl : ∀ z, A z = true → X z) :
    Allocation I u.hierarchy X us l (charge I.vertices.length η) := by
  have fee := charge_ge I.vertices.length u.mesh
  have mesh := u.mesh
  refine ⟨by grind,u.ledger.valid,?_,?_⟩
  · intro z out
    have no : A z = false := by have := incl z; grind
    have := u.cap z no
    grind
  rintro D (old | ⟨p,m,rfl⟩)
  · left
    intro z dz
    obtain ⟨no,paid⟩ := u.ledger.saturated D old z dz
    have le := Rat.mul_le_mul_of_nonneg_right u.order (I.positive z)
    exact ⟨_,le,u.ledger.cap z no,by grind⟩
  left
  intro z dz
  have ap := u.extra p m
  exact ⟨l * I.w z + η,by grind,u.cap z (ap.finite z dz),ap.paid z dz⟩

theorem compatible : Compatible u.hierarchy (graph fs) full :=
  fun _ _ _ d _ => u.history.subtree d

end Addition

end

end Orienteering.Growth.Param
