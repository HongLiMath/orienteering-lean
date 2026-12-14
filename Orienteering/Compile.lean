import Orienteering.Deviations

/-! The nonmonotone branch can be specified using only unrounded arcs.
Rounding, discarding overlarge arcs, the order of processing and the
existence of the required run are handled here. -/
namespace Orienteering.Program
open DP
variable {V : Type}

structure Network (V : Type) where
  sink : Nat
  arcs : List (Arc V)

def columns (n : Nat) := 256 * n * n
def tick (n : Nat) (h : Rat) := h / (128 * (n : Rat))
def limit (n : Nat) (h : Rat) := (columns n : Rat) * tick n h

def rounded (n : Nat) (h : Rat) (e : Arc V) : Arc V :=
  {e with units := Grid.up (tick n h) e.cost (columns n)}

def pass (N : Network V) (n : Nat) (h : Rat) :=
  (N.arcs.filter (fun e => decide (e.cost ≤ limit n h))).map (rounded n h)

def compile (N : Network V) (n : Nat) (h : Rat) : Graph V :=
  ⟨N.sink,columns n,tick n h,0,Grid.passes (pass N n h) (2*n)⟩

theorem schedule_size (N : Network V) (n : Nat) (h : Rat) :
    (compile N n h).edges.length ≤ 2*n*N.arcs.length := by
  simp only [compile,Grid.passes_size,pass,List.length_map]
  exact Nat.mul_le_mul_left _ (List.length_filter_le _ _)

theorem tick_spec {n : Nat} {h : Rat} (hn : 0 < n) (hh : 0 ≤ h) :
    0 ≤ tick n h ∧ 128*(n : Rat)*tick n h = h := by
  have pos : 0 < 128*(n : Rat) := Rat.mul_pos (by decide) (Rat.natCast_lt_natCast.mpr hn)
  have eq : 128*(n : Rat)*tick n h = h := by
    rw [Rat.mul_comm]
    exact Rat.div_mul_cancel (Rat.ne_of_gt pos)
  refine ⟨Rat.not_lt.mp ?_,eq⟩
  intro neg
  have := Rat.mul_lt_mul_of_pos_right neg pos
  rw [Rat.mul_comm (tick n h),eq,Rat.zero_mul] at this
  exact Rat.not_le.mpr this hh

theorem pass_mem {N : Network V} {n : Nat} {h : Rat} {e : Arc V} :
    e ∈ pass N n h ↔ ∃ f ∈ N.arcs, f.cost ≤ limit n h ∧ rounded n h f = e := by
  simp only [pass,List.mem_map,List.mem_filter,decide_eq_true_eq]
  grind

/-- All options for one interval have the same endpoints. This is a
local condition, independent of the schedule and of integer columns. -/
inductive Joins (N : Network V) : Nat → Nat → List (Slot V) → Prop where
  | empty (v : Nat) : Joins N v v []
  | next {u v w : Nat} {s : Slot V} {ss : List (Slot V)} :
      (∀ e ∈ s.menu, e ∈ N.arcs ∧ e.src = u ∧ e.dst = v) →
      Joins N v w ss → Joins N u w (s::ss)

variable {N : Network V} {i j n : Nat} {h : Rat} {ss : List (Slot V)} {es : List (Arc V)}

theorem Joins.nonneg (joins : Joins N i j ss) (sel : Selection ss es)
    (ok : ∀ e ∈ N.arcs, 0 ≤ e.cost) : 0 ≤ cost es := by
  induction joins generalizing es with
  | empty => cases sel; exact Rat.le_refl
  | next menu _ ih =>
    cases sel with
    | cons em rest =>
      have := ok _ (menu _ em).1
      have := ih rest
      rw [cost,total]
      unfold cost at *
      grind

theorem Joins.run (joins : Joins N i j ss) (sel : Selection ss es)
    (ok : ∀ e ∈ N.arcs, 0 ≤ e.cost) (costBound : cost es ≤ limit n h)
    (p : Entry V) (history : List (Arc V)) (k : Nat) (room : ss.length ≤ k)
    (hr : Run (compile N n h) history p) (src : p.node = i) :
    ∃ q, Run (compile N n h) (Grid.passes (pass N n h) k ++ history) q ∧
      q.node = j ∧ q.steps = p.steps + ss.length ∧
      q.credit = p.credit + score es ∧ q.cost = p.cost + cost es := by
  induction joins generalizing es p history k with
  | empty =>
    cases sel
    exact ⟨p,hr.ignore _,src,rfl,(Rat.add_zero _).symm,(Rat.add_zero _).symm⟩
  | @next u v w s ss menu tail ih =>
    cases sel with
    | @cons _ e _ es em rest =>
      obtain ⟨inN,head,dst⟩ := menu _ em
      have := ok _ inN
      have := tail.nonneg rest ok
      change e.cost + cost es ≤ _ at costBound
      have yes := (pass_mem (n := n) (h := h)).mpr
        (show ∃ f ∈ N.arcs, f.cost ≤ limit n h ∧ rounded n h f = rounded n h e from
          ⟨e,inN,by grind,rfl⟩)
      rw [List.length_cons] at room
      cases k with
      | zero => omega
      | succ k =>
        have step := hr.pick yes (src.trans head.symm)
        obtain ⟨q,hq,d,steps,credit,len⟩ := ih rest (by grind) _ _ k (by omega) step dst
        rw [Grid.passes,List.append_assoc]
        refine ⟨q,hq,d,?_,?_,?_⟩
        · simp only [push,List.length_cons] at steps ⊢
          omega
        · change q.credit = p.credit + (e.credit + score es)
          rw [← Rat.add_assoc]
          exact credit
        · change q.cost = p.cost + (e.cost + cost es)
          rw [← Rat.add_assoc]
          exact len

variable (I : Instance V) [DecidableEq V] {a b : V} {l : Labels V}

structure Valid (a b : V) (N : Network V) (l : Labels V) : Prop where
  first : l.vertex 0 = a
  last : l.vertex N.sink = b
  nodes : ∀ e ∈ N.arcs, e.dst ≤ N.sink
  arcs : ∀ e ∈ N.arcs, ∃ tail paid, ArcData I l a e tail paid

theorem Valid.nonneg (lab : Valid I a b N l) (e : Arc V) (mem : e ∈ N.arcs) : 0 ≤ e.cost := by
  obtain ⟨tail,_,data⟩ := lab.arcs e mem
  have := data.length
  have := direct_le I (l.vertex e.src) (l.vertex e.dst) tail
  have := I.triangle a (l.vertex e.src) (l.vertex e.dst)
  grind

theorem value_nonneg (xs : List V) : 0 ≤ value I xs := by
  unfold value
  generalize I.vertices = vs
  induction vs with
  | nil => exact Rat.le_refl
  | cons v vs ih =>
    have := I.positive v
    rw [collect]
    split <;> grind

theorem Valid.compile (lab : Valid I a b N l) (hn : 0 < n) (hh : 0 ≤ h) :
    Labelled I a b (Program.compile N n h) l := by
  have pos := (tick_spec hn hh).1
  refine ⟨lab.first,lab.last,value_nonneg I _,?_,pos,?_,?_⟩
  · intro e he
    obtain ⟨f,m,_,rfl⟩ := pass_mem.mp (Grid.mem_pass he)
    exact lab.nodes f m
  · intro e he
    obtain ⟨f,m,le,rfl⟩ := pass_mem.mp (Grid.mem_pass he)
    obtain ⟨a,b,c,_⟩ := Grid.up_spec pos (lab.nonneg I f m) (columns n) le
    exact ⟨a,b,c⟩
  · intro e he
    obtain ⟨f,m,_,rfl⟩ := pass_mem.mp (Grid.mem_pass he)
    obtain ⟨tail,paid,d⟩ := lab.arcs f m
    exact ⟨tail,paid,d.path,d.length,d.keep,d.fresh,d.assign,d.visit,d.credit⟩

end Orienteering.Program
