import Orienteering.CarveShell

namespace Orienteering.Discount.Carve

variable {V : Type} {I : Instance V} {x : V} {D L j : Nat} {h r : Rat} {xs : List V}
  {cs : List (List V)}

/-- The algorithm reads only the ordered starts, including repeated starts. -/
def pack (I : Instance V) (h : Rat) (D L : Nat) : Nat → List V → List (List V)
  | 0, _ | _+1, [] => []
  | n+1, x::ys =>
    let i := pick I h x (x::ys) D L
    ball I h x (x::ys) i :: pack I h D L n (outside I h x (x::ys) (i+1))

structure Packed (I : Instance V) (h r : Rat) (D : Nat)
    (xs : List V) (cs : List (List V)) : Prop where
  diam : ∀ c ∈ cs, Narrow I r c
  sep : cs.Pairwise (Far I h)
  full : ∀ c ∈ cs, ∃ test, c = xs.filter test
  account : ∃ lost, (cs.flatten ++ lost).Perm xs ∧ D*lost.length ≤ cs.flatten.length

theorem Packed.from_list (p : Packed I h r D xs cs) {c : List V} (mem : c ∈ cs) (hx : x ∈ c) :
    x ∈ xs := by
  obtain ⟨lost,eq,_⟩ := p.account
  exact eq.subset (List.mem_append.mpr (.inl (List.mem_flatten.mpr ⟨c,mem,hx⟩)))

theorem Packed.add (p : Packed I h r D (outside I h x xs (j+1)) cs)
    (nn : 0 ≤ h) (diam : Narrow I r (ball I h x xs j))
    (budget : D*(shell I h x xs j).length ≤ (ball I h x xs j).length) :
    Packed I h r D xs (ball I h x xs j :: cs) := by
  constructor
  · intro c mc
    rcases List.mem_cons.mp mc with eq|m
    · exact eq ▸ diam
    exact p.diam c m
  · exact List.pairwise_cons.mpr ⟨fun _ m u mu v mv =>
      far_ball I h x xs j u mu v (p.from_list m mv),p.sep⟩
  · intro c m
    rcases List.mem_cons.mp m with eq|mo
    · exact ⟨_,eq⟩
    obtain ⟨q,cq⟩ := p.full c mo
    rw [outside,List.filter_filter] at cq
    exact ⟨_,cq⟩
  obtain ⟨lost,eq,le⟩ := p.account
  refine ⟨shell I h x xs j ++ lost,?_,?_⟩
  · apply List.Perm.trans _ (split I nn x xs j)
    apply List.Perm.trans _ (eq.append_left (ball I h x xs j ++ shell I h x xs j))
    simp only [List.flatten_cons,List.append_assoc]
    apply List.Perm.append_left
    rw [← List.append_assoc,← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  · rw [List.flatten_cons,List.length_append,List.length_append,Nat.mul_add]
    exact Nat.add_le_add budget le

theorem packed (I : Instance V) (nn : 0 ≤ h) (pos : 0 < D) (small : xs.length < L^4)
    {n : Nat} (fuel : xs.length ≤ n) :
    Packed I h ((layers D L:Rat)*h) D xs (pack I h D L n xs) := by
  induction n generalizing xs with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs
    exact ⟨by simp [pack],by simp [pack],by simp [pack],⟨[],by simp [pack]⟩⟩
  | succ n ih =>
    cases xs with
    | nil => exact ⟨by simp [pack],by simp [pack],by simp [pack],⟨[],by simp [pack]⟩⟩
    | cons x ys =>
      obtain ⟨top,low⟩ := pick_spec I (List.mem_cons_self (a := x) (l := ys)) nn pos small
      have dec := smaller I nn (List.mem_cons_self (a := x) (l := ys)) (pick I h x (x::ys) D L)
      rw [pack]
      exact (ih (Nat.lt_trans dec small) (by omega)).add nn (narrow_ball I x _ nn top) (thin nn low)

end Orienteering.Discount.Carve
