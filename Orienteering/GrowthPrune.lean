import Orienteering.GrowthTree

namespace Orienteering.Growth
open Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {s : State V} {A : V → Bool}
  {t lam : Rat} {x y : V} {o : Offer V}

variable {fs : List (Frame V)} {D B : Region V}


def members (xs : List V) : Region V := fun z => z ∈ xs
def accepts (p : V → Bool) : Region V := fun z => p z = true

/-- Enumerate all block removals allowed by the actual growth record. -/
def candidates (fs : List (Frame V)) : List (V → Bool) :=
  fs.filterMap fun f =>
    match f.move.2 with
    | .join _ _ => none
    | .deactivate x => some (fun z => decide (f.before.rep z = f.before.rep x))

theorem rules_iff : Rule fs D ↔ ∃ p ∈ candidates fs, D = accepts p := by
  constructor
  · rintro ⟨f,hf,x,e,rfl⟩
    refine ⟨fun z => decide (f.before.rep z = f.before.rep x),List.mem_filterMap.mpr ⟨f,hf,?_⟩,?_⟩
    · simp [e]
    · funext z; simp [State.cell,accepts]
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨f,hf,e⟩ := List.mem_filterMap.mp hp
    cases k : f.move.2 with
    | join => simp [k] at e
    | deactivate x =>
      simp [k] at e
      subst p
      exact ⟨f,hf,x,k,by funext z; simp [accepts,State.cell]⟩

def boundaryList (es : Pairs V) (xs : List V) (p : V → Bool) :=
  (es ++ es.map Prod.swap).filter fun e =>
    decide (e.1 ∈ xs ∧ e.2 ∈ xs ∧ p e.1 = true ∧ ¬ p e.2 = true)

def alone : Pairs V → Bool
  | [] => false
  | e :: t => t.all (fun b => decide (b = e))

theorem alone_iff {es : Pairs V} :
    alone es = true ↔ ∃ e ∈ es, ∀ b ∈ es, b = e := by
  cases es with
  | nil => simp [alone]
  | cons e t =>
    simp only [alone,List.all_eq_true,decide_eq_true_eq,List.mem_cons]
    constructor
    · intro all
      exact ⟨e,.inl rfl,fun b hb => hb.elim id (all b)⟩
    · rintro ⟨b,_,all⟩ v hv
      exact (all v (.inr hv)).trans (all e (.inl rfl)).symm

theorem boundary_iff {p : V → Bool} {xs : List V} :
    (x,y) ∈ boundaryList (links fs) xs p ↔ Cut (graph fs) (members xs) (accepts p) x y := by
  simp only [boundaryList,List.mem_filter,decide_eq_true_eq,List.mem_append,List.mem_map,
    Cut,graph,accepts,members]
  have eq : (∃ e ∈ links fs, Prod.swap e = (x,y)) ↔ (y,x) ∈ links fs := by
    constructor
    · rintro ⟨⟨a,b⟩,m,e⟩; simp at e; grind
    intro m; exact ⟨(y,x),m,rfl⟩
  rw [eq]
  grind

def eligible (es : Pairs V) (xs : List V) (p : V → Bool) := alone (boundaryList es xs p)

theorem eligible_iff {p : V → Bool} {xs : List V} :
    eligible (links fs) xs p = true ↔ Leaf (graph fs) (members xs) (accepts p) := by
  rw [eligible,alone_iff]
  constructor
  · rintro ⟨⟨x,y⟩,m,h⟩
    refine ⟨x,y,boundary_iff.mp m,fun a b cut => ?_⟩
    exact Prod.mk.inj (h (a,b) (boundary_iff.mpr cut))
  · rintro ⟨x,y,m,h⟩
    refine ⟨(x,y),boundary_iff.mpr m,?_⟩
    rintro ⟨a,b⟩ mab
    exact Prod.ext (h a b (boundary_iff.mp mab)).1 (h a b (boundary_iff.mp mab)).2

def sweep (es : Pairs V) (ps : List (V → Bool)) (xs : List V) : Nat → List V
  | 0 => xs
  | n+1 =>
    match ps.filter (eligible es xs) with
    | [] => xs
    | p :: _ => sweep es ps (xs.filter (fun z => !p z)) n

theorem sweep_spec (h : History I A lam fs s) {xs : List V} {n : Nat} (fuel : xs.length ≤ n) :
    let F := members (sweep (links fs) (candidates fs) xs n)
    Blocks h.hierarchy (graph fs) (members xs) F ∧ Stable h.hierarchy (graph fs) F := by
  induction n generalizing xs with
  | zero =>
    refine ⟨.stop _,?_⟩
    rintro C _ ⟨x,y,cut,_⟩
    have m : x ∈ xs := cut.1
    have := List.length_pos_of_mem m
    omega
  | succ n ih =>
    simp only [sweep]
    split
    · next eq =>
      refine ⟨.stop _,?_⟩
      intro C rule leaf
      obtain ⟨p,m,rfl⟩ := rules_iff.mp rule
      have inside := List.mem_filter.mpr ⟨m,eligible_iff.mpr leaf⟩
      simp [eq] at inside
    · next p ps eq =>
      have m : p ∈ (candidates fs).filter (eligible (links fs) xs) := eq.symm ▸ List.Mem.head _
      obtain ⟨rule,chosen⟩ := List.mem_filter.mp m
      have leaf := eligible_iff.mp chosen
      obtain ⟨x,y,ex⟩ := leaf
      have px : p x = true := ex.1.2.2.1
      have lt : (xs.filter (fun z => !p z)).length < xs.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨x,ex.1.1,by simp [px]⟩
      obtain ⟨later,done⟩ := ih (xs := xs.filter (fun z => !p z)) (by omega)
      have sub : members (xs.filter (fun z => !p z)) = rest (members xs) (accepts p) := by
        funext v; simp [members,rest,accepts]
      rw [sub] at later
      exact ⟨.cut (rules_iff.mpr ⟨p,rule,rfl⟩) ⟨x,y,ex⟩ later,done⟩

def kept (I : Instance V) (fs : List (Frame V)) :=
  sweep (links fs) (candidates fs) I.vertices I.vertices.length

theorem History.pruned (h : History I A lam fs s) :
    Blocks h.hierarchy (graph fs) full (members (kept I fs)) ∧
    Stable h.hierarchy (graph fs) (members (kept I fs)) := by
  have a := sweep_spec h (Nat.le_refl I.vertices.length)
  have eq : members I.vertices = full := by
    funext x; exact propext (iff_of_true (I.complete x) trivial)
  dsimp only at a
  rw [eq] at a
  exact a

end Orienteering.Growth
