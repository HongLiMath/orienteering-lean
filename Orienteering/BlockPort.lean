import Orienteering.OuterBlock

namespace Orienteering.Discount

open DP Growth
variable {V E : Type} [DecidableEq V] [DecidableEq E] {u v x y : V}
  {a e : E} {es ds : List E} {ends : E → V × V} {w d f : E → Rat}
  {t s : Rat}

variable {all bs top : List (Block V)} {b c r : Block V} {I : Instance V}
  {qs : List (V × V)} {io : Bool}

omit [DecidableEq E] [DecidableEq V]


def ConstantOn (top : List (Block V)) (m : V → Bool) :=
  ∀ b ∈ top, ∀ x y, b.mask x → b.mask y → m x = m y

def Away (top : List (Block V)) (x : V) := ∀ b ∈ top, ¬b.mask x

def owner (top : List (Block V)) (x : V) := top.find? (fun b => b.mask x)
def representative (I : Instance V) (b : Block V) (x : V) := (I.vertices.find? b.mask).getD x

/-- A normal vertex uses one label. A contracted set uses two labels
with a common representative, one for outgoing and one for incoming arcs. -/
abbrev Port (V : Type) := V × Option Bool

def tag (I : Instance V) (top : List (Block V)) (x : V) (out : Bool) : Port V :=
  match owner top x with
  | none => (x,none)
  | some b => (representative I b x, some out)

def wiring (I : Instance V) (top : List (Block V)) (ends : E → V × V) (e : E) :=
  (tag I top (ends e).1 true,tag I top (ends e).2 false)

theorem owner_none : owner top x = none ↔ Away top x := List.find?_eq_none

theorem owner_mem (h : owner top x = some c) : c.mask x :=
  List.find?_some (p := fun b : Block V => b.mask x) h

theorem Flat.owner_of (flat : Flat top) (m : b ∈ top) (mx : b.mask x) :
    owner top x = some b := by
  cases h : owner top x with
  | none => exact False.elim (owner_none.mp h _ m mx)
  | some c =>
    exact congrArg some (flat c (List.mem_of_find?_eq_some h) b m x (owner_mem h) mx)

theorem rep_of (I : Instance V) (mx : b.mask x) :
    b.mask (representative I b x) ∧ ∀ y, representative I b y = representative I b x := by
  unfold representative
  cases h : I.vertices.find? b.mask with
  | none => exact False.elim (List.find?_eq_none.mp h x (I.complete x) mx)
  | some v => exact ⟨List.find?_some h,fun _ => rfl⟩

theorem tag_plain (I : Instance V) (top : List (Block V)) (x y : V) (io : Bool) :
    tag I top x io = (y,none) ↔ x = y ∧ Away top y := by
  unfold tag
  rw [← owner_none]
  cases h : owner top x <;> simp only <;> grind

theorem Flat.tag_of (flat : Flat top) (I : Instance V) (m : b ∈ top) (mx : b.mask x)
    (y : V) (i j : Bool) :
    tag I top y i = (representative I b x,some j) ↔ b.mask y ∧ i = j := by
  constructor
  · intro eq
    unfold tag at eq
    cases h : owner top y with
    | none => simp [h] at eq
    | some c =>
      simp only [h,Prod.mk.injEq,Option.some.injEq] at eq
      have my : c.mask y := owner_mem h
      have rep := (rep_of I my).1
      rw [eq.1] at rep
      have same := flat c (List.mem_of_find?_eq_some h) b m _ rep (rep_of I mx).1
      exact ⟨same ▸ my,eq.2⟩
  rintro ⟨my,rfl⟩
  simp only [tag,flat.owner_of m my,(rep_of I mx).2 y]

theorem tag_project (I : Instance V) {m : V → Bool} (ok : ConstantOn top m)
    (x : V) (io : Bool) : m (tag I top x io).1 = m x := by
  unfold tag
  cases h : owner top x with
  | none => rfl
  | some c =>
    have mx : c.mask x := owner_mem h
    exact ok _ (List.mem_of_find?_eq_some h) _ _ (rep_of I mx).1 mx

theorem Nesting.constant (h : Nesting all bs top) (m : b ∈ bs) : ConstantOn top b.mask := by
  intro a ma x y mx my
  rcases h.compatible _ ma _ m with sub | sep
  · exact (sub _ mx).trans (sub _ my).symm
  have := sep _ mx
  have := sep _ my
  grind

end Orienteering.Discount
