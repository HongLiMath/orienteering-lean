import Orienteering.MiddleFinal

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {fs gs : List (Frame V)} {i j : V}

variable {l r limit : Rat} {js : List Job} {H : Region V → Prop}
  {bs ps : List (V → Bool)} {p : V → Bool} {D B : Region V}

variable {y : V} {us ws : V → List (Atom V)}


/-- The two ordinary trees are shared between consecutive entries
of the grid. Only the additional walks are stored in this table. -/
def extras (I : Instance V) (A : V → Bool) (l r : Rat) (a x y : V) (i j : Nat) :=
  middleMenu I A l r a x y i j ++ finalMenu I A l r a x y i j

def pairSize (n : Nat) := 3*n*n + (3*n+1)*n*n

omit [DecidableEq V] in
theorem raise_price {c δ δ' x y : Rat} {s t : Slot V} (h : Bridge s c δ x y)
    (sub : s.menu ⊆ t.menu) (eq : t.target = s.target)
    (bound : s.base + δ ≤ t.base + δ') : Bridge t c δ' x y := by
  induction h with
  | stop => exact .stop _
  | decrease le _ ih => exact .decrease le ih
  | jump e m le cost _ ih => exact .jump e (sub m) le (by rw [eq]; grind) ih

noncomputable def extraCost (I : Instance V) (A : V → Bool) (l r η : Rat)
    (us ws : V → List (Atom V)) (x y : V) (zs : List V) :=
  let b := middleCost I A l η us x y zs
  let d := Addition.budget I ws (run I A r).periods x y zs η
  if b ≤ d then d else b

/-- A single table spans the actual two pruned rewards, even if the
growth trees share no nontrivial proper block. -/
theorem adjacent_table (here : job I A ∈ js) (pair : Consecutive (grid js limit η m) l r)
    (start : A x = true) (finish : A y = true) (mesh : 0 ≤ η)
    (cover : limit ≤ (m : Rat)*η) (diam : ∀ z, I.d x z ≤ limit) (a : V) (i j : Nat) :
    let table := extras I A l r a x y i j
    let f := run I A l
    let g := run I A r
    table.length ≤ pairSize I.vertices.length ∧
    (∀ e ∈ table, e.credit ≤ value I (e.emit ++ [y]) ∧ e.emit.length ≤ 2 * I.vertices.length + 1) ∧
    ∃ us ws, Ledger I A l f.periods f.last us ∧ Ledger I A r g.periods g.last ws ∧
      ∀ zs, (∀ z, A z = true → z ∈ route x y zs) →
        ∀ (slot : Slot V) (δ : Rat), slot.target = reward I x y zs →
          2 * (length I x y zs - (I.d a y - I.d a x)) + extraCost I A l r η us ws x y zs ≤
            slot.base + δ →
          table ⊆ slot.menu →
          Bridge slot (4*l) δ (value I (treeSet I A l)) (value I (treeSet I A r)) := by
  obtain ⟨first,good,us,k,mid⟩ := middle_exchange here pair start finish mesh cover diam a i j
  obtain ⟨low,last,ok,ws,g,right⟩ := endpoint_rules here pair start finish mesh cover diam a i j
  refine ⟨?_,fun e mem => (List.mem_append.mp mem).elim (good e) (ok e),us,ws,k,g,?_⟩
  · rw [extras,List.length_append]
    exact Nat.add_le_add first last
  intro zs incl slot δ target budget mem
  let temp := {slot with base := 2 * (length I x y zs - (I.d a y - I.d a x))}
  have h₁ := mid zs incl temp target rfl (fun _ t => mem (List.mem_append.mpr (.inl t)))
  have h₂ := right zs incl temp target rfl (fun _ t => mem (List.mem_append.mpr (.inr t)))
  unfold extraCost at budget
  apply Bridge.decrease low
  refine (raise_price (δ' := δ) (t := slot) h₁ (fun _ e => e) rfl ?_).append
    (raise_price h₂ (fun _ e => e) rfl ?_)
  all_goals dsimp only [temp]; dsimp only at budget; split at budget <;> grind

end Orienteering.Growth.Param
