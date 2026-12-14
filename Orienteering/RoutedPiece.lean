import Orienteering.StripFlow

/-! A route that already connects all its credited vertices needs no
completion edges. At multiplier zero the whole comparison length is
available as interior slack. Instantiate the ordinary tree record in
this case, keeping the actual metric and both actual vertex sets. -/
namespace Orienteering.Strip
open Prune
open DP
variable {V : Type}

def singletons (F : Region V) : Hierarchy V where
  block := fun A => ∃ z, A = one z
  rule := fun A => ∃ z, A = one z ∧ ¬ F z
  member := by rintro _ ⟨z,rfl,_⟩; exact ⟨z,rfl⟩
  nested := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    by_cases eq : x = y
    · subst y; exact .inl (fun _ h => h)
    · exact .inr (.inr (fun _ a b => eq (Eq.trans (Eq.symm a) b)))
  refine := by
    rintro _ ⟨z,rfl⟩
    exact .tip (fun _ _ a b => Eq.trans a (Eq.symm b))

def noEdges (V : Type) : Prune.Graph V := ⟨fun _ _ => False,fun h => h.elim⟩
def rows (V : Type) : V → List (Atom V) := fun _ => []
def prices (V : Type) (L h : Rat) : Prices V :=
  ⟨rows V,[],0,0,0,0,0,0,0,L,L,0,0,0,h,0⟩
def wholeWindow (L gain save α : Rat) : Window := ⟨L,gain,gain,save,0,α,0⟩

variable (I : Instance V)

theorem no_atoms : I.vertices.flatMap (rows V) = [] := by
  generalize I.vertices = vs
  induction vs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,ih]; rfl

theorem zero_price (F : Region V) : priceOn I (rows V) F = 0 := by
  rw [← Path.pay_eq,no_atoms]; rfl

theorem allocation (F X : Region V) : Allocation I (singletons F) X (rows V) 0 0 := by
  refine ⟨Rat.le_refl,by simp [rows],?_,?_⟩
  · intro z _
    simp only [rows,total]; grind
  · intro A _
    left
    intro z _
    exact ⟨0,by grind,Rat.le_refl,by simp only [rows,total]; grind⟩

theorem first_visit (F X : Region V) (z : V) :
    F z ∨ Covered (singletons F) F z ∨ (rows V z = [] ∧ ¬ X z) := by
  by_cases hz : F z
  · exact .inl hz
  exact .inr (.inl ⟨one z,⟨z,rfl,hz⟩,rfl,fun w hw fw => hz (Eq.mp (congrArg F hw) fw)⟩)

theorem compare_length (x y : V) (o : List V) :
    total (fun e => I.d e.1 e.2) (Path.steps x y o) = length I x y o := by
  induction o generalizing x with
  | nil => simp only [Path.steps,total,length,Rat.add_zero]
  | cons z zs ih => rw [Path.steps,total,ih,length]

theorem computed (x y : V) (o : List V) :
    Path.Computed I (rows V) (Path.vertices x y o) (length I x y o) 0 0
      (length I x y o) (length I x y o) := by
  unfold Path.Computed
  rw [no_atoms]
  have unpaid : Path.unpaid I.d [] = fun e => I.d e.1 e.2 := by
    funext e
    simp only [Path.unpaid,Path.load,total]; grind
  refine ⟨I.d,x,y,o,Path.steps x y o,rfl,List.Sublist.refl _,?_,
    (compare_length I x y o).symm,rfl,rfl,?_,?_⟩
  · intro e _; exact I.nonneg _ _
  · rw [Path.slack,unpaid,compare_length,total,Rat.add_zero]
  · rw [Path.inside,unpaid,compare_length,total,Rat.add_zero]

theorem endpoints_zero (x y : V) (o : List V) :
    Path.EndTimes I (rows V) (Path.vertices x y o) 0 0 0 := by
  unfold Path.EndTimes
  rw [no_atoms]
  exact ⟨x,y,.head _,.tail _ (List.mem_append.mpr (.inr (.head _))),rfl,
    by simp only [total]; grind,by simp only [total]; grind⟩

variable [DecidableEq V]

theorem same_value (vs : List V) : value I vs = rewardSet I (fun z => z ∈ vs) := by
  unfold value rewardSet
  generalize I.vertices = ws
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [collect,total,ih]
    by_cases h : w ∈ vs <;> simp [h]

theorem actual (x y : V) (o : List V) : reward I x y o = rewardSet I (Path.vertices x y o) :=
  same_value I (route x y o)

theorem routed (x y a : V) (o p : List V) {save α : Rat} (e : Arc V)
    (credit : e.credit = reward I x y p)
    (cost : e.cost = length I x y p + I.d a x - I.d a y)
    (transport : Transport.Routing I (I.d a y - I.d a x) save α 0
      (length I x y p) (length I x y o)) :
    Ordinary I (singletons (Path.vertices x y p)) (noEdges V)
      (Path.vertices x y p) (Path.vertices x y o) 0
      (wholeWindow (length I x y o) (I.d a y - I.d a x) save α)
      (prices V (length I x y o) (length I x y p)) e := by
  refine ⟨?_,?_,allocation I _ _,first_visit _ _,?_,?_,Rat.le_refl,?_,?_,
    computed I x y o,?_,?_,credit.trans (actual I x y p),?_,transport⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ no
    exact False.elim no
  · rintro D _ ⟨u,v,c⟩
    exact c.1.2.2.2.2.elim
  · intro t m; exact (List.not_mem_nil m).elim
  · exact (zero_price I _).symm
  · simp only [prices,integral,total]; grind
  · simp only [prices,integral,total]; grind
  · simp only [prices,total,Rat.mul_zero]
    exact endpoints_zero I x y o
  · simp only [prices,wholeWindow]; grind
  · simp only [prices,wholeWindow]; grind

end Orienteering.Strip
