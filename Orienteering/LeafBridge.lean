import Orienteering.LeafSharp

namespace Orienteering.Growth.Param

open DP Prune Prune.Path Classical
noncomputable section
variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {s : State V} {A : V → Bool} {lam : Rat} {fs : List (Frame V)}
  {M S F : Region V} {x y v : V} {xs ys : List V} {es : Pairs V}
  {rows : V → List (Atom V)}

variable {a : V} {i j : Nat} {p : V → Bool}

theorem rule_bridge (h : History I A lam fs s) (l : Ledger I A lam fs s rows)
    (fixed : A x = true) (finish : A y = true)
    (whole : Connected (graph fs) full full) (zs : List V)
    (incl : ∀ z, A z = true → z ∈ route x y zs)
    (slot : Slot V) (target : slot.target = reward I x y zs)
    (base : slot.base = 2 * (length I x y zs - (I.d a y - I.d a x)))
    (items : ruleMenu I fs s p a x y i j ⊆ slot.menu) :
    Bridge slot (4 * lam) (surcharge I rows fs x y zs)
      (value I (kept I fs)) (value I (without I fs p)) := by
  let f : Wood V := ⟨s.rep,links fs⟩
  obtain ⟨trace,ord⟩ := restore_ok h fixed whole p
  have start := h.pruned.1.root (h.safe fixed) trivial
  have stop := h.pruned.1.root (h.safe finish) trivial
  have c := trace.connected whole
  rw [Strip.same_value,Strip.same_value]
  apply trace_bridge ord.trace
  rintro ⟨F,v⟩ mem
  obtain ⟨conn,_,_⟩ := ord.stage (f := f) c mem
  obtain ⟨⟨S,pt⟩,ys,rfl,m,credit,_,price⟩ :=
    Wood.menu_covers (f := f) I a i j ord c start stop mem
  refine ⟨_,items m,by rw [credit]; exact Rat.le_refl,?_⟩
  have ub := sharp h l fixed y zs incl trace conn ((ord.stage (f := f) c mem).2.1 start) pt
  change (Wood.offer I f a x y i j ys).cost ≤ 2 * cost I (surviving fs ys) -
    2 * (I.d a y - I.d a x) at price
  dsimp only
  rw [target,base]
  grind

theorem rule_items (h : History I A lam fs s) (fixed : A x = true) (finish : A y = true)
    (whole : Connected (graph fs) full full) (p : V → Bool) (a : V) (i j : Nat) :
    (ruleMenu I fs s p a x y i j).length ≤ I.vertices.length ∧
    ∀ e ∈ ruleMenu I fs s p a x y i j,
      e.credit ≤ value I (e.emit ++ [y]) ∧ e.emit.length ≤ 2 * I.vertices.length + 1 := by
  let f : Wood V := ⟨s.rep,links fs⟩
  obtain ⟨trace,ord⟩ := restore_ok h fixed whole p
  have start := h.pruned.1.root (h.safe fixed) trivial
  have stop := h.pruned.1.root (h.safe finish) trivial
  have c := trace.connected whole
  have b := Wood.menu_size I f a x y i j (without I fs p) (restoreList I fs s p)
  exact ⟨Nat.le_trans (Nat.le_of_eq b.1) (ord.length I),by
    intro e m
    refine ⟨?_,b.2 e m⟩
    obtain ⟨⟨ys,v⟩,mem,rfl⟩ := List.mem_map.mp m
    have state : (members ys,v) ∈ Wood.states (members (without I fs p)) (restoreList I fs s p) := by
      rw [← Wood.views_eq]
      exact List.mem_map.mpr ⟨_,mem,rfl⟩
    obtain ⟨conn,sub,_⟩ := ord.stage (f := f) c state
    exact (Wood.offer_ok I a i j conn (sub start) (sub stop)).2.1⟩

/-- A single menu computed from the record covers every intervening
reward, with the surcharge displayed separately from the multiplier. -/
theorem rule_interpolation (I : Instance V) (fixed : A x = true) (finish : A y = true)
    (pos : 0 ≤ lam) (p : V → Bool) (a : V) (i j : Nat) :
    let r := run I A lam
    let menu := ruleMenu I r.periods r.last p a x y i j
    menu.length ≤ I.vertices.length ∧
    ∃ rows, Ledger I A lam r.periods r.last rows ∧
      ∀ zs, (∀ z, A z = true → z ∈ route x y zs) →
        ∀ q, value I (treeSet I A lam) < q → q ≤ value I (without I r.periods p) →
        ∃ e ∈ menu, q ≤ e.credit ∧ e.credit ≤ value I (e.emit ++ [y]) ∧
          e.cost ≤ 2 * (length I x y zs - (I.d a y - I.d a x)) +
            4 * lam * (q - reward I x y zs) + surcharge I rows r.periods x y zs := by
  have h := (record I A pos).1
  have whole := (spanning I pos fixed).2.1
  obtain ⟨rows,l⟩ := h.ledger
  have items := rule_items h fixed finish whole p a i j
  refine ⟨items.1,rows,l,?_⟩
  intro zs incl q lo hi
  let r := run I A lam
  let e := arc I A lam a x y i j
  let slot : Slot V := ⟨reward I x y zs,2*(length I x y zs - (I.d a y - I.d a x)),
    e,e,ruleMenu I r.periods r.last p a x y i j⟩
  have br := rule_bridge (a := a) (p := p) (i := i) (j := j) h l fixed finish whole zs incl
    slot rfl rfl (fun _ m => m)
  obtain ⟨w,m,gain,price⟩ := br.cross (by grind) lo hi
  exact ⟨w,m,gain,(items.2 w m).1,price⟩

end

end Orienteering.Growth.Param
