import Orienteering.ParamReplay

namespace Orienteering.Growth.Param

variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {s q : State V} {x y : V} {w v : Range} {t u z : Rat}

/-- The comparison list is independent of the next event. In particular,
it includes the zero against which a tight edge is tested when neither
of its ends is active. -/
inductive Term (V : Type) where
  | zero
  | clock
  | cash (x : V)
  | gap (x y : V)
  | halfGap (x y : V)

def evalTerm (I : Instance V) (c : Cursor V) : Term V → Rat
  | .zero => 0
  | .clock => c.time
  | .cash x => c.state.cash x
  | .gap x y => c.state.gap I x y
  | .halfGap x y => c.state.gap I x y / 2

def allTerms (I : Instance V) : List (Term V) :=
  .zero :: .clock :: (I.vertices.map Term.cash ++ I.vertices.flatMap
    (fun x => I.vertices.flatMap fun y => [.gap x y,.halfGap x y]))

omit [DecidableEq V] in
theorem listed (I : Instance V) (e : Term V) : e ∈ allTerms I := by
  cases e <;> simp [allTerms,I.complete]

def intercepts (I : Instance V) (w : Range) (p q : Cursor V) : List Rat :=
  let ts := allTerms I
  ts.flatMap fun i => ts.map fun j =>
    root (firstPoint w) (secondPoint w)
      (evalTerm I p i - evalTerm I p j) (evalTerm I q i - evalTerm I q j)

variable {P : Rat → Cursor V} {test : Rat → Bool} {c d : Cursor V}

omit [DecidableEq V] in
theorem intercept_mem (I : Instance V) (w : Range) (p q : Cursor V) (i j : Term V) :
    root (firstPoint w) (secondPoint w)
      (evalTerm I p i - evalTerm I p j) (evalTerm I q i - evalTerm I q j) ∈ intercepts I w p q :=
  List.mem_flatMap.mpr ⟨i,listed _ _,List.mem_map.mpr ⟨j,listed _ _,rfl⟩⟩

omit [DecidableEq V] in
theorem Regular.eval (a : Regular w P) (I : Instance V) (i : Term V) :
    Linear w (fun z => evalTerm I (P z) i) := by
  cases i with
  | zero => exact Linear.const _ _
  | clock => exact a.time
  | cash x => exact a.cash x
  | gap x y => exact ((Linear.const _ (I.d x y)).sub (a.age x)).sub (a.age y)
  | halfGap x y => exact (((Linear.const _ (I.d x y)).sub (a.age x)).sub (a.age y)).halve

def StableOrder (I : Instance V) (c d : Cursor V) :=
  ∀ i j, evalTerm I c i ≤ evalTerm I c j ↔ evalTerm I d i ≤ evalTerm I d j

def refineRange (I : Instance V) (test : Rat → Bool) (w : Range) (p : Rat → Cursor V) :=
  narrow test w (intercepts I w (p (firstPoint w)) (p (secondPoint w)))

omit [DecidableEq V] in
theorem refine_spec (I : Instance V) (h : Brackets test w) (a : Regular w P) :
    let v := refineRange I test w P
    Brackets test v ∧ Within v w ∧
    ∀ x y, In v x → In v y → StableOrder I (P x) (P y) := by
  obtain ⟨ok,sub,none⟩ := narrow_spec h (intercepts I w (P (firstPoint w)) (P (secondPoint w)))
  refine ⟨ok,sub,?_⟩
  intro x y mx my i j
  have f := (a.eval I i).sub (a.eval I j)
  have e := f.same h.lt sub (none _ (intercept_mem I w _ _ i j)) mx my
  grind

omit [DecidableEq V] in
theorem StableOrder.zero (h : StableOrder I c d) (x y : V) :
    c.state.gap I x y = 0 ↔ d.state.gap I x y = 0 := by
  have lo := h .zero (.gap x y)
  have hi := h (.gap x y) .zero
  simp only [evalTerm] at lo hi
  grind

abbrev Template (V : Type) := Term V × Event V

def instantiate (I : Instance V) (c : Cursor V) (o : Template V) : Offer V :=
  (evalTerm I c o.1,o.2)

def edgeTemplate (I : Instance V) (c : Cursor V) (x y : V) : Option (Template V) :=
  if c.state.rep x = c.state.rep y then none
  else if c.state.active x ∧ c.state.active y then some (.halfGap x y,.join x y)
  else if c.state.active x ∨ c.state.active y ∨ c.state.gap I x y = 0 then
    some (.gap x y,.join x y)
  else none

def vertexTemplate (c : Cursor V) (x : V) : Option (Template V) :=
  if c.state.active x ∧ c.state.fixed (c.state.rep x) = false then
    some (.cash (c.state.rep x),.deactivate x)
  else none

def templates (I : Instance V) (c : Cursor V) :=
  I.vertices.flatMap (fun x => I.vertices.filterMap (edgeTemplate I c x)) ++
    I.vertices.filterMap (vertexTemplate c)

theorem link_repr (same : Same c.state d.state) (ord : StableOrder I c d) (x y : V) :
    link I d.state x y = (edgeTemplate I c x y).map (instantiate I d) := by
  simp only [link,edgeTemplate,same.rep,same.active,ord.zero]
  split <;> (try split) <;> (try split) <;> rfl

theorem expiry_repr (same : Same c.state d.state) (I : Instance V) (x : V) :
    expiry d.state x = (vertexTemplate c x).map (instantiate I d) := by
  simp only [expiry,vertexTemplate,same.rep,same.active,same.fixed]
  split <;> rfl

theorem offers_repr (same : Same c.state d.state) (ord : StableOrder I c d) :
    offers I d.state = (templates I c).map (instantiate I d) := by
  have l : ∀ x, link I d.state x = fun y => (edgeTemplate I c x y).map (instantiate I d) :=
    fun x => funext (link_repr same ord x)
  have r : expiry d.state = fun x => (vertexTemplate c x).map (instantiate I d) :=
    funext (expiry_repr same I)
  simp only [offers,templates,l,r,List.map_append,List.map_flatMap,List.map_filterMap]

def earliest (I : Instance V) (c : Cursor V) : List (Template V) → Option (Template V)
  | [] => none
  | a :: xs =>
    match earliest I c xs with
    | none => some a
    | some b => some (if evalTerm I c a.1 ≤ evalTerm I c b.1 then a else b)

omit [DecidableEq V] in
theorem earliest_repr (ord : StableOrder I c d) (xs : List (Template V)) :
    first (xs.map (instantiate I d)) = (earliest I c xs).map (instantiate I d) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,first,ih,earliest]
    cases e : earliest I c xs with
    | none => rfl
    | some y =>
      simp only [Option.map_some,instantiate,ord x.1 y.1]
      split <;> rfl

def selection (I : Instance V) (c : Cursor V) :=
  if c.state.roots.length ≤ 1 then none else earliest I c (templates I c)

theorem selected (same : Same c.state d.state) (ord : StableOrder I c d) :
    next I d.state = (selection I c).map (instantiate I d) := by
  rw [next,selection,same.roots]
  split
  · rfl
  rw [offers_repr same ord,earliest_repr ord]

end Orienteering.Growth.Param
