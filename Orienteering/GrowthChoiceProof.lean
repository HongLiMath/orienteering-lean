import Orienteering.GrowthCaps
import Orienteering.StageProof

namespace Orienteering.Growth
open Prune DP
variable {V : Type} [DecidableEq V] {I : Instance V} {s : State V} {A : V → Bool}
  {t lam : Rat} {x y : V} {o : Offer V}

variable {fs : List (Frame V)} {D B : Region V}


open Prune.Path Program

noncomputable def plainPrices (I : Instance V) (fs : List (Frame V))
    (rows : V → List (Atom V)) (x y : V) (zs : List V) (η : Rat) : Prices V :=
  let ds := I.vertices.flatMap rows
  let xs := kept I fs
  let es := surviving fs xs
  { rows := rows, periods := fs.map (ordinaryTime xs es), rowError := η,
    edgeSlack := 0, degreeError := 0, tol := 0, time := time fs,
    common := total (common (vertices x y zs)) ds, separating := prices fs (across x y),
    slack := slack I.d ds x y zs, interior := inside I.d ds [], discount := 0,
    groups := 0, forest := cost I es, paths := 0, change := 0 }

def plainWindow (I : Instance V) (a x y : V) (zs : List V) (η : Rat) : Window :=
  ⟨length I x y zs,I.d a y - I.d a x,0,0,0,0,2 * ((I.vertices.length : Rat) * η)⟩

omit [DecidableEq V] in
theorem empty_inside (I : Instance V) (ds : List (Atom V)) : inside I.d ds [] = 0 := by
  unfold inside
  have h : total (extra []) ds = 0 := by
    refine Eq.trans (congr_total _ ?_) (sum_zero _)
    intro u _
    exact if_neg (by change ¬ (2 : Rat) ≤ 0; decide)
  rw [h,total,Rat.zero_add]

/-- This witness has the actual growth hierarchy, the actual surviving
edges, all the periods, and zero rounding error at its own multiplier. -/
theorem ordinary_proof (I : Instance V) (pos : 0 ≤ lam) (start : A x = true)
    {μ limit η : Rat} (adj : Adjacent I μ lam limit η) (diam : ∀ z, I.d x z ≤ limit)
    (finish : A y = true) (zs : List V) (incl : ∀ z, A z = true → z ∈ route x y zs)
    (a : V) (i j : Nat) :
    let fs := (run I A lam).periods
    let h := (record I A pos).1
    ∃ rows, Ordinary I h.hierarchy (graph fs) (members (kept I fs)) (vertices x y zs)
      μ (plainWindow I a x y zs η) (plainPrices I fs rows x y zs η) (arc I A lam a x y i j) := by
  let fs := (run I A lam).periods
  let xs := kept I fs
  let es := surviving fs xs
  have h := (record I A pos).1
  obtain ⟨rows,l⟩ := h.ledger
  obtain ⟨trace,stable⟩ := h.pruned
  have whole := (spanning I pos start).2.1
  have unused := integral_unused fs xs es
  have mem := surviving_spec fs xs
  have hit : ∀ e ∈ es, members xs e.1 ∧ members xs e.2 := fun e m => ⟨(mem e m).1,(mem e m).2.1⟩
  have actual : ∀ e ∈ es, (graph fs).edge e.1 e.2 := fun e m => (mem e m).2.2
  refine ⟨rows,h.forest.restrict (fun _ _ => trivial),stable,l.earlier h adj (h.deadline start diam) incl,?_,
    h.ordinary_periods start whole trace,?_,?_,?_,?_,l.comparison h x y zs (List.nil_sublist _),
    ?_,?_,Strip.same_value I xs,?_,?_⟩
  · intro z
    by_cases m : members xs z
    · exact .inl m
    exact .inr (.inl (trace.cover trivial m))
  · exact (integral_active fs xs es).trans (l.met_eq _)
  · change 0 ≤ integral Period.discount (fs.map (ordinaryTime xs es))
    rw [unused.1]; exact Rat.le_refl
  · change cost I es ≤ integral Period.incidence (fs.map (ordinaryTime xs es)) + 0
    rw [integral_edges _ _ _ hit,h.price_length actual,Rat.add_zero]
    exact Rat.le_refl
  · change integral Period.allowance (fs.map (ordinaryTime xs es)) + 0 ≤ 0 + 0
    rw [unused.2]
    exact Rat.le_refl
  · change EndTimes I rows _ _ (total Period.duration (fs.map (ordinaryTime xs es))) (3*0)
    rw [integral_duration,Rat.mul_zero]
    exact l.endpoints h (x := x) (y := y) (.head _) (.tail _ (List.mem_append.mpr (.inr (.head _))))
  · simp only [plainWindow,plainPrices]
    grind
  · change length I x y (ordinary I A lam x y) + I.d a x - I.d a y ≤
      2 * cost I (treeEdges I A lam) + 0 - 2 * (I.d a y - I.d a x) + 0 + 0
    have := (walk_spec I pos start finish).2
    have := I.triangle a x y
    grind
  · change Transport.Routing I 0 0 0 0 0 (inside I.d _ [])
    rw [empty_inside]
    refine ⟨a,0,[],by simp,rfl,?_,?_⟩ <;>
      simp only [Transport.reversed,Transport.distance,total] <;> grind

theorem adjacent_choice (I : Instance V) (pos : 0 ≤ lam) (start : A x = true)
    {μ limit η : Rat} (adj : Adjacent I μ lam limit η) (diam : ∀ z, I.d x z ≤ limit)
    (finish : A y = true) (zs : List V) (incl : ∀ z, A z = true → z ∈ route x y zs)
    (a : V) (i j : Nat) {l : Line V} (m : arc I A lam a x y i j ∈ l.slot.menu)
    (q : l.slot.target = reward I x y zs)
    (ref : l.reference = length I x y zs - (I.d a y - I.d a x))
    (sav : l.saving = 0) (err : 4 * ((I.vertices.length : Rat) * η) ≤ l.error) :
    OrdinaryChoice I μ l (arc I A lam a x y i j) := by
  obtain ⟨rows,p⟩ := ordinary_proof I pos start adj diam finish zs incl a i j
  refine ⟨m,_,_,_,_,_,_,p,q.trans (Strip.actual ..),ref.symm,sav.symm,?_⟩
  simp only [plainPrices,plainWindow]
  grind

theorem choice (I : Instance V) (pos : 0 ≤ lam) (start : A x = true)
    (finish : A y = true) (zs : List V) (incl : ∀ z, A z = true → z ∈ route x y zs)
    (a : V) (i j : Nat) {l : Line V} (m : arc I A lam a x y i j ∈ l.slot.menu)
    (q : l.slot.target = reward I x y zs)
    (ref : l.reference = length I x y zs - (I.d a y - I.d a x))
    (sav : l.saving = 0) (err : 0 ≤ l.error) :
    OrdinaryChoice I lam l (arc I A lam a x y i j) := by
  have same : Adjacent I lam lam (radius I x) 0 :=
    ⟨Rat.le_refl,Rat.le_refl,fun z => by rw [Rat.add_zero]; exact Rat.le_refl⟩
  exact adjacent_choice I pos start same (fun z => peak_ge _ (I.complete z))
    finish zs incl a i j m q ref sav (by rw [Rat.mul_zero,Rat.mul_zero]; exact err)

end Orienteering.Growth
