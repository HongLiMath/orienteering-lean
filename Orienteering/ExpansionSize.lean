import Orienteering.Expansion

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

variable {w f : Wood V} {b : State V} {z : Frame V} {idle ac cs : Cells V}

variable {n : Nat} {C : Region V} {a : V} {i j : Nat}

variable {ps qs : List (V → Bool)} {p : V → Bool} {μ fee : Rat}

open Addition (Masks)

variable {K L R : Region V} {b₀ : V → Bool}


namespace Side

def SoundMenu (I : Instance V) (y : V) (n : Nat) (es : List (Arc V)) :=
  es.length ≤ n ∧ ∀ e ∈ es, e.credit ≤ value I (e.emit ++ [y]) ∧ e.emit.length ≤ 2 * I.vertices.length + 1

theorem SoundMenu.more {es : List (Arc V)} (a : SoundMenu I y n es) (le : n ≤ m) :
    SoundMenu I y m es := ⟨Nat.le_trans a.1 le,a.2⟩

theorem SoundMenu.flat {α : Type} {ls : List α} {f : α → List (Arc V)}
    (h : ∀ z ∈ ls, SoundMenu I y n (f z)) (le : ls.length ≤ m) :
    SoundMenu I y (m*n) (ls.flatMap f) := by
  refine ⟨Nat.le_trans (many_bound _ _ (fun z mem => (h z mem).1))
    (Nat.mul_le_mul_right _ le),?_⟩
  intro e mem
  obtain ⟨z,m,k⟩ := List.mem_flatMap.mp mem
  exact (h z m).2 e k

theorem SoundMenu.append {ls es : List (Arc V)} (a : SoundMenu I y n es)
    (b : SoundMenu I y m ls) : SoundMenu I y (n+m) (es ++ ls) :=
  ⟨by rw [List.length_append]; exact Nat.add_le_add a.1 b.1,
    fun e h => (List.mem_append.mp h).elim (a.2 e) (b.2 e)⟩

theorem expansion_one (h : History I A l fs s) (fixed : A x = true) (finish : A y = true)
    (d : Block fs s (members xs)) (root : x ∈ xs) (endpt : y ∈ xs)
    (rule : Block fs s (accepts p)) (nx : ¬ accepts p x) (ny : ¬ accepts p y)
    (a : V) (i j : Nat) :
    SoundMenu I y I.vertices.length (removeAll I fs s xs a x y i j [p]) := by
  have ok : ∀ ⦃D⦄, Masks fs [p] D → Block fs s D := by
    rintro D (old | ⟨w,m,rfl⟩)
    · exact h.hierarchy.member old
    rw [List.eq_of_mem_singleton m]; exact rule
  let T := changeRules h.hierarchy (Masks fs [p]) ok
  have lists : Wood.Lists T (blockList I fs s) (candidates fs ++ [p]) := by
    refine ⟨(blockList_ok h).1,?_⟩
    intro D
    change Masks fs [p] D ↔ _
    rw [Masks,rules_iff]
    simp only [List.mem_append]
    grind
  have safe (v : V) (f : A v = true) (no : ¬ accepts p v) : Safe T v := by
    rintro D (old | ⟨w,m,rfl⟩)
    · exact h.safe f old
    rw [List.eq_of_mem_singleton m]
    exact no
  let f := historyTree fs s
  have ord := Wood.rule_order (f := f) I lists p (safe x fixed nx) root
    (h.forest.restrict (fun _ _ => trivial)) (Wood.induced_conn (h.subtree d))
    (Wood.restricted (T := T) d (fun _ t => h.subtree t))
  have trace := (Wood.survivors_ok f xs (lists.exceptFor I p).2).1
  have keep := (Wood.survivors_ok f xs lists.2).1
  have c := trace.connected (Wood.induced_conn (h.subtree d))
  have sub := Wood.menu_collects (f := f) (g := f) ord c (keep.root (safe x fixed nx) root)
    (keep.root (safe y finish ny) endpt) I a i j
  have b := Wood.menu_size I f a x y i j (bigger I fs s xs [p] p) (order I fs s xs [p] p)
  rw [removeAll,removeAll,List.append_nil]
  exact ⟨Nat.le_trans (Nat.le_of_eq b.1) (ord.length I),fun e m => ⟨sub e m,b.2 e m⟩⟩

def maskBound (n : Nat) := (3*n + 1)*n

theorem expansions_size (h : History I A l fs s) (fixed : A x = true) (finish : A y = true)
    (len : fs.length ≤ 3*I.vertices.length) (a : V) (i j : Nat) :
    SoundMenu I y (maskBound I.vertices.length * (maskBound I.vertices.length * I.vertices.length))
      (expansions I fs s a x y i j) := by
  have le : (blockList I fs s).length ≤ maskBound I.vertices.length := by
    rw [blockList_size]; exact Nat.mul_le_mul_right _ (Nat.succ_le_succ len)
  refine SoundMenu.flat ?_ (Nat.le_trans (List.length_filter_le _ _) le)
  intro c mc
  refine SoundMenu.flat ?_ (Nat.le_trans (List.length_filter_le _ _) le)
  intro p mp
  simp only [parents,branches,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at mc mp
  have block : Block fs s (members (inBlock I c)) := by
    rw [inBlock_eq]; exact ((blockList_ok h).1 _).mpr ⟨_,mc.1,rfl⟩
  exact expansion_one h fixed finish block
    (by simp [inBlock,I.complete,mc.2.1]) (by simp [inBlock,I.complete,mc.2.2])
    (((blockList_ok h).1 _).mpr ⟨_,mp.1,rfl⟩) (by simp [accepts,mp.2.1]) (by simp [accepts,mp.2.2]) a i j

end Side

end

end Orienteering.Growth.Param
