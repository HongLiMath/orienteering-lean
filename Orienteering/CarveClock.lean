import Orienteering.CarveMargin

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}


open Loops Growth.Cuts Refine Reserve
variable {t lam b : Rat} {S P : List V} {mask : V → Bool} {u v : V}


open Prune.Path Param Growth.Completion
variable {a₀ : V} {l r₁ η limit δ ε : Rat} {M p₀ : Nat}
  {links : List (V × V)} {gs : List (Group V)} {walks : Group V → List (V × V)}
  {js : List Job} {s₀ : Growth.State V}


open Growth.Completion.Restricted.Series.Landmarks

namespace Scales
variable {E q d slots : Nat} {R : Rat} (s : Scales slots (variationFactor q) E)
    {vs : List V}

def rootBound := 32*s.samples+1
def clocks := (2+5*s.maximum+s.rootBound) + (s.rootBound*s.rootBound+2*(4*cash s.budget s.diameter)) + 1
def fineDepth := 32*s.depth + (q+1)*E*s.clocks

theorem deep : 32*s.depth ≤ s.fineDepth := Nat.le_add_right _ _

omit [DecidableEq V] in
theorem pins_count {e : Trial (Node V (subdivisions d))} (m : e ∈ s.trials I d) :
    e.anchors.length ≤ 2+5*s.maximum+s.rootBound ∧ e.P.length ≤ s.rootBound := by
  obtain ⟨⟨x,y⟩,_,m₁⟩ := List.mem_flatMap.mp m
  obtain ⟨S,_,m₂⟩ := List.mem_flatMap.mp m₁
  obtain ⟨P,mp,m₃⟩ := List.mem_flatMap.mp m₂
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m₃
  have h : P.length ≤ s.rootBound := Landmark.word_length mp
  obtain ⟨le,keep,links⟩ := proposal_size mw
  refine ⟨?_,h⟩
  simp only [Trial.anchors,anchorsOf,Carve.Plan.pins,List.length_append,
    List.length_cons,List.length_map]
  omega

theorem charge_time (ep : 0 < E) (pos : 0 < R) :
    (s.clocks:Rat)*spacing q s.fineDepth R ≤ tolerance E R := by
  have nn := (samples_fit q s.fineDepth pos).1
  have h : (q+1)*E*s.clocks ≤ s.fineDepth+1 :=
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)
  have left := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h) nn
  rw [spacing_eq,Rat.natCast_mul,Rat.natCast_mul,Rat.mul_assoc,Rat.mul_assoc] at left
  change ((q+1:Nat):Rat)*((E:Rat)*((s.clocks:Rat)*spacing q s.fineDepth R)) ≤ ((q+1:Nat):Rat)*R at left
  have right := Rat.le_of_mul_le_mul_left left (Rat.natCast_pos.mpr (Nat.succ_pos q))
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr ep)
  rw [Precision.toll ep]
  exact right

theorem at_time {e : Trial (Node V (subdivisions s.fineDepth))}
    (ep : 0 < E) (pos : 0 < R) (me : e ∈ s.trials I s.fineDepth)
    (f : Region (Node V (subdivisions s.fineDepth))) :
    spacing q s.fineDepth R ≤ tolerance E R ∧
    ((e.anchors.length+cutoff (s.cfg R f) e.P:Nat):Rat)*spacing q s.fineDepth R ≤ tolerance E R := by
  have nn := (samples_fit q s.fineDepth pos).1
  have cost := s.charge_time ep pos
  obtain ⟨u,v⟩ := s.pins_count me
  have h := Nat.mul_le_mul v v
  have bound : e.anchors.length + cutoff (s.cfg R f) e.P ≤ s.clocks := by
    simp only [cutoff,cfg,stock,clocks]
    omega
  have one := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
    (show 1 ≤ s.clocks from Nat.succ_pos _)) nn
  change 1 * spacing q s.fineDepth R ≤ _ at one
  rw [Rat.one_mul] at one
  exact ⟨Rat.le_trans one cost,
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr bound) nn) cost⟩

end Scales

end Orienteering.Discount.Carve
