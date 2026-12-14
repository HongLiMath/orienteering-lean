import Orienteering.ParamCatalog

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {fs gs : List (Frame V)} {i j : V}


/-- Start with a prefix of one growth tree and complete it by scanning
the other tree in growth order. Each accepted edge unites two parts. -/
structure Wood (V : Type) where
  name : V → V
  links : Pairs V

namespace Wood

def part (f : Wood V) (v : V) : Region V := fun z => f.name z = f.name v

def graph (f : Wood V) : Prune.Graph V where
  edge u v := (u,v) ∈ f.links ∨ (v,u) ∈ f.links
  symm := Or.symm

structure Valid (f : Wood V) : Prop where
  internal : ∀ {u v}, f.graph.edge u v → f.name u = f.name v
  connected : ∀ u, Connected f.graph full (f.part u)
  forest : Forest f.graph full
  distinct : NoRepeat f.links

def add (I : Instance V) (f : Wood V) (x y : V) : Wood V :=
  if f.name x = f.name y then f else
  ⟨column I id (fun z => if f.name z = f.name y then f.name x else f.name z), (x,y) :: f.links⟩

def scan (I : Instance V) (f : Wood V) : Pairs V → Wood V
  | [] => f
  | (u,v) :: es => scan I (add I f u v) es

variable {f : Wood V} {x y z : V} {es : Pairs V}

theorem same (I : Instance V) (f : Wood V) (x y u v : V) :
    (add I f x y).name u = (add I f x y).name v ↔
    f.name u = f.name v ∨ (f.name u = f.name x ∧ f.name v = f.name y) ∨
    (f.name u = f.name y ∧ f.name v = f.name x) := by
  unfold add
  split <;> (try simp only [column_eq]) <;> grind

theorem next_edge (I : Instance V) (ne : f.name x ≠ f.name y) (i j : V) :
    (add I f x y).graph.edge i j ↔ f.graph.edge i j ∨ (i = x ∧ j = y) ∨ (i = y ∧ j = x) := by
  simp [add,ne,graph]
  grind

theorem retain (I : Instance V) (x y : V) (edge : f.graph.edge i j) :
    (add I f x y).graph.edge i j := by
  by_cases eq : f.name x = f.name y
  · rw [add,if_pos eq]; exact edge
  exact (next_edge I eq _ _).mpr (.inl edge)

omit [DecidableEq V] in
theorem connected_more {b : Wood V} {D : Region V} (c : Connected f.graph full D)
    (le : ∀ ⦃u v⦄, f.graph.edge u v → b.graph.edge u v) : Connected b.graph full D := by
  intro H u v a d e k m n
  obtain ⟨i,j,⟨_,_,l,r,ij⟩,di,dj⟩ := c H u v a d e k m n
  exact ⟨i,j,⟨trivial,trivial,l,r,le ij⟩,di,dj⟩

theorem Valid.add (a : Valid f) (I : Instance V) (x y : V) : Valid (add I f x y) := by
  by_cases ne : f.name x = f.name y
  · rw [Wood.add,if_pos ne]; exact a
  have xy : (Wood.add I f x y).graph.edge x y := (next_edge I ne _ _).mpr (.inr (.inl ⟨rfl,rfl⟩))
  have conn (z : V) : Connected (Wood.add I f x y).graph full (f.part z) :=
    connected_more (a.connected z) (fun _ _ e => retain I x y e)
  constructor
  · intro i j e
    rw [same]
    rcases (next_edge I ne _ _).mp e with old | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl (a.internal old)
    · exact .inr (.inl ⟨rfl,rfl⟩)
    exact .inr (.inr ⟨rfl,rfl⟩)
  · intro z
    by_cases hit : f.name z = f.name x ∨ f.name z = f.name y
    · have eq : (Wood.add I f x y).part z = Prune.merge (f.part x) (f.part y) := by
        funext v
        simp only [part,same,Prune.merge]
        grind
      rw [eq]
      exact (conn x).mergeAlong (conn y) trivial trivial rfl rfl xy
    · have eq : (Wood.add I f x y).part z = f.part z := by
        funext v
        simp only [part,same]
        grind
      rw [eq]
      exact conn z
  · apply relink_forest a.forest (J := f.part x) (x := x) (y := y)
    · refine ⟨⟨trivial,trivial,rfl,Ne.symm ne,xy⟩,?_⟩
      rintro u v ⟨_,_,ux,vx,e⟩
      rcases (next_edge I ne _ _).mp e with old | eq | ⟨rfl,rfl⟩
      · exact (vx ((a.internal old).symm.trans ux)).elim
      · exact eq
      exact (vx rfl).elim
    · intro u v _ _ side
      rw [next_edge I ne]
      unfold part at side
      grind
  · rw [Wood.add,if_neg ne]
    refine List.pairwise_cons.mpr ⟨?_,a.distinct⟩
    intro e m
    have old : f.name e.1 = f.name e.2 := a.internal (.inl m)
    grind

theorem Valid.scan (a : Valid f) (I : Instance V) (es : Pairs V) : Valid (scan I f es) := by
  induction es generalizing f with
  | nil => exact a
  | cons e es ih => exact ih (a.add I e.1 e.2)

theorem scan_append (I : Instance V) (f : Wood V) (as bs : Pairs V) :
    scan I f (as ++ bs) = scan I (scan I f as) bs := by
  induction as generalizing f with
  | nil => rfl
  | cons e as ih =>
    obtain ⟨u,v⟩ := e
    rw [List.cons_append,scan,ih]; rfl

theorem scan_preserves (I : Instance V) (es : Pairs V) (old : f.graph.edge i j) :
    (scan I f es).graph.edge i j := by
  induction es generalizing f with
  | nil => exact old
  | cons e es ih => exact ih (retain I e.1 e.2 old)

theorem origins (e : (scan I f es).graph.edge i j) :
    f.graph.edge i j ∨ (i,j) ∈ es ∨ (j,i) ∈ es := by
  induction es generalizing f with
  | nil => exact .inl e
  | cons p es ih =>
    obtain ⟨u,v⟩ := p
    rw [scan] at e
    have h := ih e
    by_cases eq : f.name u = f.name v
    · rw [add,if_pos eq] at h; simp only [List.mem_cons]; grind
    rw [next_edge I eq] at h
    simp only [List.mem_cons,Prod.mk.injEq]
    grind

end Wood

end Orienteering.Growth.Param
