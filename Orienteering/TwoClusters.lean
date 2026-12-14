import Orienteering.Shortfall

/-! A family with unit rewards and distances 1 and 10. This lower
bound concerns the implementation in Adaptive, not the problem. -/
namespace Orienteering.TwoClusters
variable (n : Nat)

abbrev Node (n : Nat) := Fin (n+5)
def a : Node n := ⟨0,by omega⟩
def b : Node n := ⟨1,by omega⟩
def z : Node n := ⟨2,by omega⟩
def u : Node n := ⟨3,by omega⟩
def v : Node n := ⟨4,by omega⟩

def side (i : Node n) := decide (i.val < 2)
def dist (i j : Node n) : Rat :=
  if i = j then 0 else if side n i = side n j then 1 else 10

def model : Instance (Node n) where
  vertices := List.finRange (n+5)
  once := by
    apply List.pairwise_iff_getElem.mpr
    intro i j il jl lt eq
    rw [List.getElem_finRange,List.getElem_finRange] at eq
    have same : i = j := congrArg Fin.val eq
    omega
  complete := by
    intro x
    apply List.mem_iff_getElem.mpr
    refine ⟨x.val,by rw [List.length_finRange]; exact x.isLt,?_⟩
    rw [List.getElem_finRange]; rfl
  d := dist n
  diag := by intro i; simp [dist]
  symm := by intro i j; unfold dist; grind
  nonneg := by intro i j; unfold dist; split <;> first | decide | split <;> decide
  triangle := by
    intro i j k
    unfold dist
    repeat' split
    all_goals first | decide | grind
  w := fun _ => 1
  positive := by intro _; decide

theorem metric : ∀ i j, i ≠ j → 0 < (model n).d i j := by
  intro i j ne
  change 0 < dist n i j
  rw [dist,if_neg ne]
  split <;> decide

theorem far (w : Node n) (h : w ≠ a n) (k : w ≠ b n) :
    (model n).d (a n) w = 10 := by
  have big : 2 ≤ w.val := by
    have nw : w.val ≠ 0 := fun e => h (Fin.ext e)
    have nw' : w.val ≠ 1 := fun e => k (Fin.ext e)
    omega
  change dist n (a n) w = 10
  simp [dist,Ne.symm h,side,show (a n).val = 0 from rfl,Nat.not_lt.mpr big]

theorem rejected : Adaptive.ready (model n) (a n) (b n) 10 .start .finish = false := by
  apply Incident.rejected (model n) (z := z n) (u := u n) (v := v n)
  · rfl
  · rfl
  · rfl
  · intro e; have bad : 4 = 3 := congrArg Fin.val e; contradiction
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,Fin.ext_iff,a,b,z]; decide
  · exact (show (0 : Rat) < 1 by decide)
  · exact far n

theorem size : (model n).vertices.length = n + 5 := List.length_finRange

theorem feasible : (model n).d (a n) (z n) ≤ 10 := Rat.le_refl

theorem expensive :
    2^(n+4) ≤ Adaptive.eachStrip (model n) (a n) (z n) (Adaptive.fallback (model n)) := by
  have ne : b n ≠ a n := by simp [a,b]
  have nt : b n ≠ z n := by intro eq; have h : 1 = 2 := congrArg Fin.val eq; contradiction
  have guessed : (10 : Rat) ∈ Grid.radii (model n) :=
    List.mem_flatMap.mpr ⟨_,(model n).complete (a n),
      List.mem_map.mpr ⟨_,(model n).complete (z n),rfl⟩⟩
  have diam (i j) : (model n).d i j ≤ 10 := by
    change dist n i j ≤ 10
    unfold dist
    split <;> first | decide | split <;> decide
  have result := Adaptive.fallback_lower (model n) ne nt guessed diam (rejected n)
  rw [size] at result
  exact result

theorem lower : 2^(n+4) ≤ Adaptive.work (model n) (a n) (z n) 10 :=
  Nat.le_trans (expensive n) (Nat.le_add_left _ _)
end Orienteering.TwoClusters
