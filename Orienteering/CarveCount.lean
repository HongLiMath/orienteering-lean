import Orienteering.CarvePack

namespace Orienteering.Discount.Carve

variable {V : Type} {I : Instance V} {D K : Nat} {h r : Rat} {xs ys : List V}
  {cs : List (List V)} {c : List V}

def large (K : Nat) (cs : List (List V)) := cs.filter fun c => decide (K < c.length)

theorem large_bound (K : Nat) (cs : List (List V)) :
    (large K cs).length*(K+1) ≤ cs.flatten.length := by
  induction cs with
  | nil => simp [large]
  | cons c cs ih =>
    unfold large at *
    rw [List.filter_cons,List.flatten_cons,List.length_append]
    split
    · rename_i h
      have := of_decide_eq_true h
      rw [List.length_cons,Nat.succ_mul]
      omega
    omega

theorem Packed.mass (p : Packed I h r D xs cs) :
    cs.flatten.length ≤ xs.length := by
  obtain ⟨_,perm,_⟩ := p.account
  rw [← perm.length_eq,List.length_append]; omega

theorem Packed.few (p : Packed I h r D xs cs) (K : Nat) :
    (large K cs).length*(K+1) ≤ xs.length := Nat.le_trans (large_bound K cs) p.mass

variable [DecidableEq V]

def missed (cs : List (List V)) (x : V) := decide (x ∉ cs.flatten)

theorem Packed.loss (p : Packed I h r D xs cs) (sub : ys.Sublist xs) :
    D*(ys.filter (missed cs)).length ≤ xs.length := by
  obtain ⟨ls,perm,le⟩ := p.account
  have empty : cs.flatten.filter (missed cs) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v m
    simp [missed,m]
  have size := (sub.filter (missed cs)).length_le
  rw [← (perm.filter (missed cs)).length_eq,List.filter_append,empty,List.nil_append] at size
  exact Nat.le_trans (Nat.mul_le_mul_left D (Nat.le_trans size (List.length_filter_le _ ls)))
    (Nat.le_trans le p.mass)

def occurs (c : List V) (x : V) := decide (x ∈ c)

theorem filtered (sep : cs.Pairwise (Far I h)) (nn : 0 ≤ h) (m : c ∈ cs) :
    cs.flatten.filter (occurs c) = c := by
  induction cs with
  | nil => contradiction
  | cons b bs ih =>
    obtain ⟨cross,rest⟩ := List.pairwise_cons.mp sep
    have disj : ∀ y ∈ b, y ∉ bs.flatten := by
      intro y my mem
      obtain ⟨a,ma,mt⟩ := List.mem_flatten.mp mem
      have lt := cross a ma y my y mt
      rw [I.diag] at lt
      exact Rat.not_le.mpr lt nn
    rw [List.flatten_cons,List.filter_append]
    rcases List.mem_cons.mp m with eq|mem
    · subst b
      have no : bs.flatten.filter (occurs c) = [] := by
        apply List.filter_eq_nil_iff.mpr
        exact fun y my h => disj y (of_decide_eq_true h) my
      rw [no,List.append_nil]
      exact List.filter_eq_self.mpr fun _ q => decide_eq_true q
    have no : b.filter (occurs c) = [] := by
      apply List.filter_eq_nil_iff.mpr
      exact fun y my h => disj y my (List.mem_flatten.mpr ⟨c,mem,of_decide_eq_true h⟩)
    rw [no,List.nil_append,ih rest mem]

theorem Packed.capacity (p : Packed I h r D xs cs) (mem : c ∈ cs)
    (sub : ys.Sublist xs) : (ys.filter (occurs c)).length ≤ c.length := by
  obtain ⟨test,eq⟩ := p.full c mem
  have h : xs.filter (occurs c) = c := by
    have only : c.filter (occurs c) = c :=
      List.filter_eq_self.mpr fun _ q => decide_eq_true q
    apply Eq.trans _ only
    conv => rhs; rw [eq,List.filter_filter]
    apply List.filter_congr
    intro u m
    by_cases hu : u ∈ c
    · have hit := (List.mem_filter.mp (show u ∈ xs.filter test from eq ▸ hu)).2
      simp [← eq,hit]
    simp [← eq,occurs,hu]
  have le := (sub.filter (occurs c)).length_le
  rwa [h] at le

end Orienteering.Discount.Carve
