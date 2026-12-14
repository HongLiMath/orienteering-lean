import Orienteering.Quotient

/-! The degree count is for the actual list of crossing edges.
Connected cells may all be contracted. In the exchange case at most
one occupied cell needs to be split. -/
namespace Orienteering.Prune
variable {V : Type} {G E : Graph V} {T : Hierarchy V} {F U J A S : Region V}
    {cs ac idle : Cells V} {es : Pairs V} {v : V}

theorem number_zero {xs : List V} (none : ∀ x ∈ xs, ¬ A x) : number xs A = 0 := by
  classical
  unfold number
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨n,t⟩ := List.forall_mem_cons.mp none
    simp only [List.filter_cons,decide_eq_true_eq,if_neg n,ih t]

theorem number_pos {xs : List V} (h : v ∈ xs) (yes : A v) : 0 < number xs A := by
  have lt := number_strict (A := fun _ => False) xs (fun _ k => k.elim) h yes (fun t => t)
  rw [number_zero (fun _ _ t => t)] at lt
  exact lt

theorem number_one {xs : List V} (nd : xs.Nodup)
    (unique : ∀ x ∈ xs, ∀ y ∈ xs, A x → A y → x = y) : number xs A ≤ 1 := by
  classical
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨xnot,tail⟩ := List.nodup_cons.mp nd
    by_cases ax : A x
    · have z : number xs A = 0 := number_zero (fun y hy ay =>
        xnot ((unique x (.head _) y (.tail _ hy) ax ay).symm ▸ hy))
      unfold number at *
      simp only [List.filter_cons,decide_eq_true_eq,if_pos ax,List.length_cons,z,Nat.le_refl]
    · have s := ih tail (fun a ha b hb => unique a (.tail _ ha) b (.tail _ hb))
      unfold number at *
      simpa only [List.filter_cons,decide_eq_true_eq,if_neg ax] using s

theorem unique_of_one {xs : List V} {p q : V} (h : number xs A ≤ 1)
    (hp : p ∈ xs) (hq : q ∈ xs) (ap : A p) (aq : A q) : p = q := by
  apply Classical.byContradiction
  intro ne
  have pos := number_pos (A := fun x => A x ∧ x ≠ q) hp ⟨ap,ne⟩
  have lt := number_strict (A := fun x => A x ∧ x ≠ q) xs
    (fun _ t => t.1) hq aq (fun t => t.2 rfl)
  omega

def touches (A : Region V) (e : V × V) := A e.1 ∨ A e.2

noncomputable def deg (es : Pairs V) (A : Region V) : Nat := number es (touches A)
noncomputable def mass (es : Pairs V) : Cells V → Nat
  | [] => 0
  | D :: ds => deg es D + mass es ds

theorem mass_append (es : Pairs V) (cs ds : Cells V) :
    mass es (cs ++ ds) = mass es cs + mass es ds := by
  induction cs with
  | nil => simp [mass]
  | cons c cs ih => simp [mass,ih,Nat.add_assoc]

theorem mass_cons (e : V × V) (es : Pairs V) (cs : Cells V) :
    mass (e :: es) cs = mass es cs + number cs (fun C => touches C e) := by
  classical
  induction cs with
  | nil => rfl
  | cons D ds ih =>
    rw [mass,mass,ih]
    unfold deg number
    simp only [List.filter_cons,decide_eq_true_eq]
    split <;> grind

theorem two_incident (e : V × V) (nd : cs.Nodup) (apart : Apart cs) :
    number cs (fun D => touches D e) ≤ 2 := by
  have unit : ∀ w, number cs (fun D => D w) ≤ 1 := by
    intro w
    apply number_one nd
    intro A a B b aw bw
    exact Classical.byContradiction fun ne => apart a b ne aw bw
  have add : ∀ ds : Cells V, number ds (fun D => touches D e) ≤
      number ds (fun D => D e.1) + number ds (fun D => D e.2) := by
    classical
    intro ds
    unfold number touches
    induction ds with
    | nil => exact Nat.le_refl _
    | cons D ds ih =>
      simp only [List.filter_cons,decide_eq_true_eq]
      split <;> split <;> split <;> grind
  exact Nat.le_trans (add cs) (Nat.add_le_add (unit _) (unit _))

theorem mass_le (nd : cs.Nodup) (apart : Apart cs) : mass es cs ≤ 2 * es.length := by
  induction es with
  | nil =>
    have z (xs : Cells V) : mass [] xs = 0 := by
      induction xs with
      | nil => rfl
      | cons c cs ih => rw [mass,ih]; rfl
    rw [z]; exact Nat.zero_le _
  | cons e es ih =>
    rw [mass_cons,List.length_cons]
    have := two_incident e nd apart
    omega

/-- The inactive cells avoid the protected root. All actual edges
leaving such a cell occur in es in one of the two orientations. -/
structure Boundary (G : Graph V) (F : Region V) (es : Pairs V) (A : Region V) : Prop where
  nontrivial : ∃ x y, Cut G F A x y
  has : ∀ ⦃i j⦄, Cut G F A i j → (i,j) ∈ es ∨ (j,i) ∈ es

theorem Boundary.lower (h : Boundary G F es A) : 1 ≤ deg es A := by
  obtain ⟨i,j,c⟩ := h.nontrivial
  rcases h.has c with d | d
  · exact number_pos d (.inl c.2.2.1)
  · exact number_pos d (.inr c.2.2.1)

theorem Boundary.only (h : Boundary G F es A) (low : deg es A < 2) : Leaf G F A := by
  obtain ⟨i,j,c⟩ := h.nontrivial
  refine ⟨i,j,c,?_⟩
  intro p q d
  have he : number es (touches A) ≤ 1 := Nat.le_of_lt_succ low
  have ci := c.2.2.1
  have cj := c.2.2.2.1
  have dp := d.2.2.1
  rcases h.has c with t | t <;> rcases h.has d with u | u
  · exact Prod.mk.inj (unique_of_one he u t (.inl dp) (.inl ci))
  · have eq := Prod.mk.inj (unique_of_one he u t (.inr dp) (.inl ci))
    exact (cj (eq.2 ▸ dp)).elim
  · have eq := Prod.mk.inj (unique_of_one he u t (.inl dp) (.inr ci))
    exact (cj (eq.1 ▸ dp)).elim
  · exact (Prod.mk.inj (unique_of_one he u t (.inr dp) (.inr ci))).symm

theorem twice (h : ∀ D ∈ idle, 2 ≤ deg es D) :
    2 * idle.length ≤ mass es idle := by
  induction idle with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    obtain ⟨l,r⟩ := List.forall_mem_cons.mp h
    rw [mass,List.length_cons]
    have := ih r
    omega

/-- A loss of one incidence is possible only at the unique cell
containing v. The charge for the active chain is then zero. -/
theorem idle_mass (nd : idle.Nodup) (apart : Apart idle)
    (bd : ∀ D ∈ idle, Boundary G F es D)
    (mark : ∀ D ∈ idle, Leaf G F D → D v) :
    2 * idle.length ≤ mass es idle + 1 := by
  induction idle with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨notin,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨b,bs⟩ := List.forall_mem_cons.mp bd
    obtain ⟨m,ms⟩ := List.forall_mem_cons.mp mark
    rw [List.length_cons,mass]
    by_cases low : deg es c < 2
    · have cv := m (b.only low)
      have two : 2 * cs.length ≤ mass es cs := by
        apply twice
        intro D d
        apply Nat.le_of_not_lt
        intro bad
        have ne : c ≠ D := fun eq => notin (eq.symm ▸ d)
        exact apart (.head _) (.tail _ d) ne cv (ms D d ((bs D d).only bad))
      have := b.lower
      omega
    · have := ih nd' (fun _ _ a d => apart (.tail _ a) (.tail _ d)) bs ms
      omega

end Orienteering.Prune
