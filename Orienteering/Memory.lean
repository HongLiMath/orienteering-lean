import Orienteering.StripRecords

/-! Prefixes forget all vertices more than R below the highest
projection reached. In a comparison path any remaining vertex is
within distance 2R of that highest vertex. -/
namespace Orienteering.Prefix
open Strip Grid
variable {V : Type} {a u v h x y : V} {I : Instance V} {R : Rat} {xs ys vs : List V}

theorem snoc {vs : List V} (ne : vs ≠ []) : ∃ ys y, vs = ys++[y] := by
  induction vs with
  | nil => contradiction
  | cons z zs ih =>
    by_cases e : zs = []
    · exact ⟨[],z,by rw [e]; rfl⟩
    obtain ⟨ys,y,rfl⟩ := ih e
    exact ⟨z::ys,y,rfl⟩

theorem first_left (ne : xs ≠ []) (s : starts x (xs++ys)) : starts x xs := by
  cases xs with
  | nil => contradiction
  | cons z zs =>
    obtain ⟨t,h⟩ := s
    exact ⟨zs,by rw [← (List.cons.inj h).1]⟩

theorem small_left (sm : Small I a R (xs++ys)) : Small I a R xs := by
  induction xs with
  | nil => trivial
  | cons u xs ih =>
    cases xs with
    | nil => trivial
    | cons v vs => exact ⟨sm.1,ih sm.2⟩

theorem has_order (m : u ∈ vs) (n : v ∈ vs) :
    u = v ∨ (u,v) ∈ pairs vs ∨ (v,u) ∈ pairs vs := by
  induction vs with
  | nil => contradiction
  | cons z zs ih =>
    rcases List.mem_cons.mp m with rfl | um <;> rcases List.mem_cons.mp n with rfl | vm
    · exact .inl rfl
    · exact .inr (.inl (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,vm,rfl⟩))))
    · exact .inr (.inr (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,um,rfl⟩))))
    rcases ih um vm with eq | f | b
    · exact .inl eq
    · exact .inr (.inl (List.mem_append.mpr (.inr f)))
    · exact .inr (.inr (List.mem_append.mpr (.inr b)))

def Highest (I : Instance V) (a h : V) (vs : List V) :=
  h ∈ vs ∧ ∀ v ∈ vs, I.d a v ≤ I.d a h

def higher (I : Instance V) (a h v : V) := if I.d a h < I.d a v then v else h

theorem higher_le (I : Instance V) (a h v : V) :
    I.d a h ≤ I.d a (higher I a h v) := by unfold higher; split <;> grind

theorem Highest.more (top : Highest I a h vs) (v : V) : Highest I a (higher I a h v) (vs++[v]) := by
  unfold higher
  obtain ⟨m,max⟩ := top
  simp only [Highest,List.mem_append,List.mem_singleton]
  split <;> grind

def bank (I : Instance V) (a : V) (R : Rat) (h : V) :=
  I.vertices.filter fun v =>
    decide (I.d a h - R ≤ I.d a v ∧ I.d a v ≤ I.d a h ∧ I.d h v ≤ 2*R)

theorem bank_spec (I : Instance V) (a : V) (R : Rat) (h v : V) :
    v ∈ bank I a R h ↔ I.d a h - R ≤ I.d a v ∧ I.d a v ≤ I.d a h ∧ I.d h v ≤ 2*R := by
  simp [bank,I.complete]

theorem Highest.near (pos : 0 ≤ R) (lim : Limited I a R vs) (top : Highest I a h vs)
    (m : v ∈ vs) (le : I.d a h - R ≤ I.d a v) : v ∈ bank I a R h := by
  have up := top.2 v m
  refine (bank_spec I a R h v).mpr ⟨le,up,?_⟩
  rcases has_order top.1 m with eq | f | b
  · rw [eq,I.diag]; grind
  · have := (Grid.projection I (a := a) (x := h) (y := v) pos (lim _ f)).2
    grind
  · have := (Grid.projection I (a := a) (x := v) (y := h) pos (lim _ b)).2
    rw [I.symm]; grind

/-- Agreement only in the band that a continuation can reach. -/
def Agree (I : Instance V) (a : V) (R : Rat) (h : V) (xs ys : List V) :=
  ∀ v, I.d a h - R ≤ I.d a v → (v ∈ xs ↔ v ∈ ys)

theorem Agree.more (same : Agree I a R h xs ys) (v : V) :
    Agree I a R (higher I a h v) (xs++[v]) (ys++[v]) := by
  intro z le
  have := higher_le I a h v
  have old := same z (by grind)
  simp only [List.mem_append,List.mem_singleton,old]

theorem next_visible (pos : 0 ≤ R) (lim : Limited I a R (vs++[v])) (top : Highest I a h vs) :
    I.d a h - R ≤ I.d a v := by
  have := backtrack pos lim ((pairs_join vs [v] (h,v)).mpr (.inr (.inr ⟨top.1,.head _⟩)))
  grind

variable [DecidableEq V]

theorem value_more (I : Instance V) (same : v ∈ xs ↔ v ∈ ys)
    (ge : value I xs ≤ value I ys) :
    value I (xs++[v]) ≤ value I (ys++[v]) := by
  have delta : value I (xs++[v]) - value I xs = value I (ys++[v]) - value I ys := by
    unfold value
    generalize I.vertices = ws
    induction ws with
    | nil => rfl
    | cons z ws ih =>
      simp only [collect,List.mem_append,List.mem_singleton]
      by_cases eq : z = v
      · subst z; simp only [same]; grind
      · simp only [eq,or_false]; grind
  grind

def mask (I : Instance V) (a : V) (R : Rat) (h : V) (vs : List V) :=
  (bank I a R h).filter (fun v => decide (v ∈ vs))

def fits (I : Instance V) (a : V) (R : Rat) (h : V) (vs : List V) :=
  vs.all fun v => decide (I.d a h - R ≤ I.d a v → v ∈ bank I a R h)

theorem mask_eq (ok : fits I a R h xs = true) (v : V) (le : I.d a h - R ≤ I.d a v) :
    v ∈ mask I a R h xs ↔ v ∈ xs := by
  have incl := List.all_eq_true.mp ok
  simp only [mask,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun m => ⟨of_decide_eq_true (incl v m) le,m⟩⟩

theorem Agree.fits_of (same : Agree I a R h xs vs)
    (pos : 0 ≤ R) (lim : Limited I a R vs) (top : Highest I a h vs) :
    fits I a R h xs = true := by
  apply List.all_eq_true.mpr
  intro z m
  exact decide_eq_true (fun l => top.near pos lim ((same z l).mp m) l)

theorem agree_of_key (fx : fits I a R h xs = true) (fy : fits I a R h ys = true)
    (eq : mask I a R h xs = mask I a R h ys) : Agree I a R h xs ys := by
  intro z l
  rw [← mask_eq fx z l,← mask_eq fy z l,eq]

end Orienteering.Prefix
