import Orienteering.CommonAllocation

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {fs gs : List (Frame V)} {i j : V}

variable {l r limit : Rat} {js : List Job} {H : Region V → Prop}
  {bs ps : List (V → Bool)} {p : V → Bool} {D B : Region V}

def Represents (H : Region V → Prop) (bs : List (V → Bool)) :=
  ∀ D, H D ↔ ∃ b ∈ bs, D = accepts b

def matchMask (I : Instance V) (bs : List (V → Bool)) (p : V → Bool) :=
  bs.any (fun b => Wood.allVertices I (fun z => b z == p z))

omit [DecidableEq V] in
theorem matchMask_iff (h : Represents H bs) :
    matchMask I bs p = true ↔ H (accepts p) := by
  rw [h]
  simp only [matchMask,List.any_eq_true,Wood.all_iff,beq_iff_eq]
  constructor
  · rintro ⟨b,m,eq⟩
    exact ⟨b,m,by rw [show b = p from funext eq]⟩
  rintro ⟨b,m,e⟩
  refine ⟨b,m,fun v => ?_⟩
  have t := congrFun e v
  simp only [accepts] at t
  grind

def commonList (I : Instance V) (fs : List (Frame V)) (s : State V)
    (gs : List (Frame V)) (q : State V) :=
  (blockList I fs s).filter (matchMask I (blockList I gs q))

theorem commonList_ok (hf : History I A l fs s) (hg : History I A r gs q) :
    Represents (joint fs s gs q) (commonList I fs s gs q) := by
  intro D
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨p,m,rfl⟩ := ((blockList_ok hf).1 _).mp a
    exact ⟨p,List.mem_filter.mpr ⟨m,(matchMask_iff (blockList_ok hg).1).mpr b⟩,rfl⟩
  rintro ⟨p,m,rfl⟩
  obtain ⟨a,b⟩ := List.mem_filter.mp m
  exact ⟨((blockList_ok hf).1 _).mpr ⟨p,a,rfl⟩,(matchMask_iff (blockList_ok hg).1).mp b⟩

def isPiece (I : Instance V) (bs ps : List (V → Bool)) (p : V → Bool) :=
  ps.any fun b => Wood.included I p b && bs.all fun c =>
    decide (Wood.included I c b = true → Wood.included I p c = true → Wood.included I c p = true)

omit [DecidableEq V] in
theorem isPiece_ok (h : Represents H bs) (rules : Represents (Rule fs) ps) (hp : H (accepts p)) :
    isPiece I bs ps p = true ↔ Piece fs H (accepts p) := by
  simp only [isPiece,List.any_eq_true,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    Wood.included_iff]
  constructor
  · rintro ⟨b,m,sub,maximal⟩
    refine ⟨hp,_,(rules _).mpr ⟨b,m,rfl⟩,sub,?_⟩
    intro C c
    obtain ⟨u,e,rfl⟩ := (h _).mp c
    exact maximal u e
  rintro ⟨_,B,b,sub,maximal⟩
  obtain ⟨w,m,rfl⟩ := (rules _).mp b
  exact ⟨w,m,sub,fun c e => maximal _ ((h _).mpr ⟨c,e,rfl⟩)⟩

def commonRules (I : Instance V) (fs : List (Frame V)) (s : State V)
    (gs : List (Frame V)) (q : State V) :=
  let bs := commonList I fs s gs q
  bs.filter fun p => isPiece I bs (candidates fs) p || isPiece I bs (candidates gs) p

theorem commonRules_ok (hf : History I A l fs s) (hg : History I A r gs q) :
    Represents (pieces fs gs (joint fs s gs q)) (commonRules I fs s gs q) := by
  have h := commonList_ok hf hg
  intro D
  have f : Represents (Rule fs) (candidates fs) := fun _ => rules_iff
  have g : Represents (Rule gs) (candidates gs) := fun _ => rules_iff
  constructor
  · intro p
    have d : joint fs s gs q D := p.elim (fun a => a.1) (fun a => a.1)
    obtain ⟨w,m,rfl⟩ := (h D).mp d
    refine ⟨w,List.mem_filter.mpr ⟨m,?_⟩,rfl⟩
    rw [Bool.or_eq_true,isPiece_ok h f d,isPiece_ok h g d]
    exact p
  rintro ⟨p,m,rfl⟩
  obtain ⟨a,b⟩ := List.mem_filter.mp m
  have d := (h _).mpr ⟨p,a,rfl⟩
  rw [Bool.or_eq_true,isPiece_ok h f d,isPiece_ok h g d] at b
  exact b

theorem commonRules_size (I : Instance V) (fs : List (Frame V)) (s : State V)
    (gs : List (Frame V)) (q : State V) :
    (commonRules I fs s gs q).length ≤ (fs.length + 1) * I.vertices.length := by
  rw [← blockList_size I fs s]
  exact Nat.le_trans (List.length_filter_le _ _) (List.length_filter_le _ _)

end Orienteering.Growth.Param
