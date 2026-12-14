import Orienteering.ForwardGraph

/-! Every strictly increasing comparison path has a run in one of the
graphs constructed without access to that path. -/
namespace Orienteering.Grid
open DP
variable {V : Type} (I : Instance V)

def Forward (a x b : V) : List V → Prop
  | [] => I.d a x < I.d a b
  | y::ys => I.d a x < I.d a y ∧ Forward a y b ys

variable [DecidableEq V]

theorem gain_split (x : V) (ys : List V) : value I (x :: ys) ≤ value I [x] + value I ys :=
  value_cover I (by intro v hv; simpa using hv)

theorem follow {a b : V} {h : Rat} (xs : List V) (x : V)
    (f : Forward I a x b xs) (c : Bounded I a h x b xs)
    (p : Entry V) (history : List (Arc V)) (k : Nat)
    (room : xs.length+1 ≤ k)
    (run : Run (build I a b h) history p)
    (node : p.node ≤ size I) (atx : vertex I a b p.node = x) :
    ∃ q, Run (build I a b h) (passes (arcs I a b h) k ++ history) q ∧
      q.node = size I ∧ q.steps = p.steps + xs.length + 1 ∧
      p.credit + value I (xs ++ [b]) ≤ q.credit ∧
      q.cost = p.cost + length I x b xs + I.d a x - I.d a b := by
  induction xs generalizing x p history k with
  | nil =>
    cases k with
    | zero => omega
    | succ k =>
      have edge : arc I a b h p.node (size I) ∈ arcs I a b h :=
        (arc_mem I).mpr ⟨_,node,_,Nat.le_refl _,by rw [atx,sink_vertex]; exact f,
          by rw [atx,sink_vertex]; exact c,rfl⟩
      rw [passes,List.append_assoc]
      refine ⟨_,(run.pick edge rfl).ignore _,rfl,rfl,?_,?_⟩
      · simp only [List.nil_append,push,arc,sink_vertex]
        exact Rat.le_refl
      · simp only [push,arc,atx,sink_vertex,length,step]
        grind
  | cons y ys ih =>
    rw [Forward] at f
    rw [Bounded] at c
    rw [List.length_cons] at room
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨j,hj,aty⟩ := all_vertices I a b y
      have edge : arc I a b h p.node j ∈ arcs I a b h :=
        (arc_mem I).mpr ⟨_,node,_,hj,by rw [atx,aty]; exact f.1,
          by rw [atx,aty]; exact c.1,rfl⟩
      obtain ⟨q,hr,endq,steps,gain,cost⟩ := ih y f.2 c.2 _ _ k (by omega)
        (run.pick edge rfl) hj aty
      rw [passes,List.append_assoc]
      refine ⟨q,hr,endq,?_,?_,?_⟩
      · simp only [push,List.length_cons] at steps ⊢
        omega
      · simp only [push,arc,aty] at gain
        rw [List.cons_append]
        have := gain_split I y (ys ++ [b])
        grind
      · simp only [push,arc,atx,aty,step] at cost
        rw [length]
        grind

def graphs : Family V := fun a b => (guesses I a).map (build I a b)

theorem graphs_size : FamilySize (graphs I) (I.vertices.length * I.vertices.length) (cap I) := by
  intro a b _
  constructor
  · rw [graphs,List.length_map]
    exact guess_count I a
  · intro g hg
    obtain ⟨h,_,rfl⟩ := List.mem_map.mp hg
    simp only [build]
    split <;> omega

theorem increasing (a b : V) (o : List V) (simple : (route a b o).Nodup)
    (inc : Forward I a a b o) :
    ∃ g ∈ graphs I a b, (∃ l, Labelled I a b g l) ∧ Witness I a b o g := by
  obtain ⟨h,hm,pos,ok,le,large,count⟩ := path_scale I a b o simple
  obtain ⟨p,hr,dest,steps,gain,cost⟩ := follow I o a inc ok _ _ _ count
    (Run.init (g := build I a b h)) (Nat.zero_le _) rfl
  rw [List.append_nil] at hr
  refine ⟨_,List.mem_map.mpr ⟨h,hm,rfl⟩,⟨_,labelled I a b pos⟩,
    .increasing (size I) h p ⟨unit_eq I h,?_,large⟩ le hr dest ?_ ?_ ?_⟩
  · by_cases hz : h = 0
    · left
      have e := unit_eq I h
      have np := factor I
      have upos := unit_pos I pos
      change unit I h = 0
      apply Classical.byContradiction
      intro hn
      have := Rat.mul_pos np (show 0 < unit I h by grind)
      grind
    · right
      simp only [build, if_neg hz,cap]
  · simp only [start,Nat.zero_add] at steps
    omega
  · exact Rat.le_trans (gain_split I a (o ++ [b])) gain
  · simp only [start,I.diag,Rat.add_zero,Rat.zero_add] at cost
    unfold excess
    rw [cost]
    exact Rat.le_refl

theorem quota (a b : V) (o : List V) (simple : (route a b o).Nodup)
    (inc : Forward I a a b o) :
    ∃ w ∈ walks (graphs I) a b, reward I a b o ≤ reward I a b w ∧
      excess I a b w ≤ 2 * excess I a b o := by
  obtain ⟨g,hg,⟨l,lab⟩,cert⟩ := increasing I a b o simple inc
  obtain ⟨w,hw,hle,hc⟩ := list_of_witness I (Labelled.sound I lab) cert
  exact ⟨w,List.mem_flatMap.mpr ⟨g,hg,hw⟩,hle,hc⟩

end Orienteering.Grid
