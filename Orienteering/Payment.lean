import Orienteering.Sequence
import Orienteering.Leaf

/-! Appendix C.3. Price allocations are divided into rows indexed by
the paying vertex. Only payments actually assigned to vertices are
listed. A partially spent penalty may leave a deficit. -/
namespace Orienteering.Prune
open DP
open Classical
noncomputable section
variable {V : Type} {T : Hierarchy V} {E G : Graph V}
    {M F S X : Region V} {v z : V}

def rewardSet (I : Instance V) (A : Region V) :=
  total (fun z => if A z then I.w z else 0) I.vertices

def hits (A D : Region V) := ∃ v, A v ∧ D v

structure Atom (V : Type) where
  cell : Region V
  price : Rat
  nonneg : 0 ≤ price

def paid (F : Region V) (d : Atom V) := if hits F d.cell then d.price else 0

def chainPay (S : Region V) (v : V) (d : Atom V) :=
  if Sub d.cell S ∧ d.cell v then d.price else 0

def internal (B : Region V) (d : Atom V) := if Sub d.cell B then d.price else 0

def priceOn (I : Instance V) (rows : V → List (Atom V)) (F : Region V) :=
  total (fun z => total (paid F) (rows z)) I.vertices

def chainPrice (I : Instance V) (rows : V → List (Atom V)) (S : Region V) (v : V) :=
  total (fun z => total (chainPay S v) (rows z)) I.vertices

theorem sum_diff {A : Type} (f g h k : A → Rat) (xs : List A)
    (ineq : ∀ d ∈ xs, f d - g d ≤ h d + k d) :
    total f xs - total g xs ≤ total h xs + total k xs := by
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih =>
    obtain ⟨l,r⟩ := List.forall_mem_cons.mp ineq
    specialize ih r
    simp only [total]
    grind

theorem sum_neg {A : Type} (f : A → Rat) (xs : List A) :
    total (fun x => -f x) xs = - total f xs := by
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih => simp only [total,ih]; grind

theorem sum_sub {A : Type} (f g : A → Rat) (xs : List A) :
    total (fun x => f x - g x) xs = total f xs - total g xs := by
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih => simp only [total,ih]; grind

theorem sum_zero {A : Type} (xs : List A) : total (fun _ => (0 : Rat)) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total,ih,Rat.zero_add]

theorem lower_chain (S : Region V) (v : V) (d : Atom V) : 0 ≤ chainPay S v d := by
  unfold chainPay
  split
  · exact d.nonneg
  · exact Rat.le_refl

/-- Data of the price allocation at one step. For an ordinary removable
block, the total unassigned internal penalty bounds each vertex's own
unassigned part. An additional truncation rule may instead be disjoint
from X with every paying ancestor meeting X. -/
structure Allocation (I : Instance V) (T : Hierarchy V) (X : Region V)
    (rows : V → List (Atom V)) (lam err : Rat) : Prop where
  error : 0 ≤ err
  owner : ∀ z, ∀ d ∈ rows z, T.block d.cell ∧ d.cell z
  cap : ∀ z, ¬ X z → total Atom.price (rows z) ≤ lam * I.w z + err
  rule : ∀ ⦃D⦄, T.rule D →
    (∀ z, D z → ∃ penalty : Rat,
      lam * I.w z ≤ penalty ∧ total Atom.price (rows z) ≤ penalty ∧
      penalty - total (internal D) (rows z) ≤ err) ∨
    (Away D X ∧ ∀ z, D z → ∀ d ∈ rows z, ¬ Sub d.cell D → hits X d.cell)

variable {I : Instance V} {rows : V → List (Atom V)} {lam err : Rat}

/-- For a removed vertex or the next leaf, choose a covering rule D.
Every internal payment still seen by F is on the chain of v. -/
theorem cover_payment (p : Point T E G M F S v)
    (mz : M z ∨ Covered T M z) (lost : ¬ rest F (one v) z) :
    ∃ D, T.rule D ∧ D z ∧ ∀ C, T.block C → C z → Sub C D → hits F C →
      Sub C S ∧ C v := by
  rcases mz.symm with ⟨D,d,dz,away⟩ | mz
  ·
    refine ⟨D,d,dz,?_⟩
    rintro C _ _ sub ⟨x,fx,cx⟩
    exact (away (sub cx) (p.retained fx)).elim
  by_cases zv : z = v
  · subst z
    exact ⟨S,p.rule,p.inside,fun _ _ cv s _ => ⟨s,cv⟩⟩
  have nf : ¬ F z := fun f => lost ⟨f,zv⟩
  rcases p.chain mz nf with ⟨D,d,dz,away⟩ | ⟨sz,h⟩
  · refine ⟨D,d,dz,?_⟩
    rintro C _ _ sub ⟨x,fx,cx⟩
    exact (away (sub cx) fx).elim
  · refine ⟨S,p.rule,sz,?_⟩
    rintro C block cz sub ⟨x,fx,cx⟩
    exact ⟨sub,h block sub cz fx cx⟩

/-- Compare the two allocations one row at a time. D is a rule
covering an omitted vertex. Any internal price still seen by F is
bounded by the extra price assigned to the row. -/
theorem row_comparison {K : Region V} (alloc : Allocation I T X rows lam err)
    (prior : ∀ w, M w ∨ Covered T M w ∨ (rows w = [] ∧ ¬ X w))
    (subK : Sub K F) (extra : Atom V → Rat) (nonneg : ∀ d, 0 ≤ extra d)
    (lost : ∀ z, M z ∨ Covered T M z → ¬ K z →
      ∃ D, T.rule D ∧ D z ∧ ∀ d ∈ rows z, Sub d.cell D → paid F d ≤ extra d) (z : V) :
    total (paid F) (rows z) - total (paid X) (rows z) ≤ total extra (rows z) +
      (lam * ((if K z then I.w z else 0) - (if X z then I.w z else 0)) + err) := by
  have er := alloc.error
  by_cases kept : K z
  · rw [if_pos kept]
    by_cases xz : X z
    · rw [if_pos xz]
      have h := sum_diff (paid F) (paid X) extra (fun _ => 0) (rows z) (by
        intro d hd
        have dz := (alloc.owner z d hd).2
        have fx : hits F d.cell := ⟨z,subK kept,dz⟩
        have xx : hits X d.cell := ⟨z,xz,dz⟩
        simp only [paid,if_pos fx,if_pos xx]
        have := nonneg d
        grind)
      rw [sum_zero] at h
      grind
    · rw [if_neg xz]
      have h := sum_diff (paid F) (paid X) extra Atom.price (rows z) (by
        intro d _
        have := nonneg d
        have := d.nonneg
        unfold paid
        split <;> split <;> grind)
      have := alloc.cap z xz
      grind
  rw [if_neg kept]
  by_cases mz : M z ∨ Covered T M z
  · obtain ⟨D,r,dz,covered⟩ := lost z mz kept
    rcases alloc.rule r with reg | ⟨avoid,hitsX⟩
    · obtain ⟨pen,hpen,ht,deficit⟩ := reg z dz
      by_cases xz : X z
      · rw [if_pos xz]
        have h := sum_diff (paid F) (paid X) extra (fun d => -internal D d) (rows z) (by
          intro d hd
          have hx : hits X d.cell := ⟨z,xz,(alloc.owner z d hd).2⟩
          have eq : paid X d = d.price := if_pos hx
          simp only [eq,internal]
          split
          · rename_i sub
            have := covered d hd sub
            grind
          · have := nonneg d
            have := d.nonneg
            unfold paid
            split <;> grind)
        rw [sum_neg] at h
        grind
      · rw [if_neg xz]
        have h := sum_diff (paid F) (paid X) extra
            (fun d => d.price - internal D d) (rows z) (by
          intro d hd
          have px : 0 ≤ paid X d := by
            unfold paid
            split
            · exact d.nonneg
            · exact Rat.le_refl
          simp only [internal]
          split
          · rename_i sub
            have := covered d hd sub
            grind
          · have := nonneg d
            have := d.nonneg
            unfold paid at *
            split <;> grind)
        rw [sum_sub] at h
        grind
    · rw [if_neg (avoid dz)]
      have h := sum_diff (paid F) (paid X) extra (fun _ => 0) (rows z) (by
        intro d hd
        have := d.nonneg
        by_cases sub : Sub d.cell D
        · have hv := covered d hd sub
          have px : 0 ≤ paid X d := by unfold paid; split <;> grind
          grind
        · have eq : paid X d = d.price := if_pos (hitsX z dz d hd sub)
          rw [eq]
          have := nonneg d
          unfold paid
          split <;> grind)
      rw [sum_zero] at h
      grind
  · obtain ⟨none,nx⟩ := show rows z = [] ∧ ¬ X z from by have := prior z; grind
    rw [none,if_neg nx]
    simp only [total]
    grind

/-- A row contributes only those portions of chain prices allocated
to its own vertex. Summing these bounds counts no portion twice. -/
theorem payment_row (p : Point T E G M F S v) (alloc : Allocation I T X rows lam err)
    (prior : ∀ w, M w ∨ Covered T M w ∨ (rows w = [] ∧ ¬ X w)) (z : V) :
    total (paid F) (rows z) - total (paid X) (rows z) ≤
    total (chainPay S v) (rows z) +
      (lam * ((if rest F (one v) z then I.w z else 0) - (if X z then I.w z else 0)) + err) := by
  apply row_comparison alloc prior (K := rest F (one v)) (fun _ h => h.1)
    (chainPay S v) (lower_chain S v) _ z
  intro w mw gone
  obtain ⟨D,r,dw,chain⟩ := cover_payment p mw gone
  refine ⟨D,r,dw,?_⟩
  intro d hd sub
  unfold paid
  split
  · rename_i hit
    have owner := alloc.owner w d hd
    rw [chainPay,if_pos (chain d.cell owner.1 owner.2 sub hit)]
    exact Rat.le_refl
  · exact lower_chain S v d

theorem ordinary_payment (alloc : Allocation I T X rows lam err)
    (prior : ∀ w, F w ∨ Covered T F w ∨ (rows w = [] ∧ ¬ X w)) :
    priceOn I rows F - priceOn I rows X ≤
      lam * (rewardSet I F - rewardSet I X) + (I.vertices.length : Rat) * err := by
  have row := row_comparison (F := F) (K := F) alloc prior (fun _ h => h)
    (fun _ => 0) (fun _ => Rat.le_refl) (by
      intro w hw gone
      obtain ⟨D,r,dw,sep⟩ := hw.resolve_left gone
      refine ⟨D,r,dw,?_⟩
      intro d _ sub
      have miss : ¬ hits F d.cell := by
        rintro ⟨x,fx,cx⟩
        exact sep (sub cx) fx
      rw [paid,if_neg miss]
      exact Rat.le_refl)
  unfold priceOn rewardSet
  generalize I.vertices = vs
  induction vs with
  | nil => simp only [total,List.length_nil]; grind
  | cons z vs ih =>
    have hz := row z
    rw [sum_zero] at hz
    simp only [total,List.length_cons,Rat.natCast_add]
    have eq (a b c d : Rat) :
        lam * ((a+b) - (c+d)) = lam * (a-c) + lam * (b-d) := by grind
    rw [eq,Rat.add_mul]
    grind

theorem payment (p : Point T E G M F S v) (alloc : Allocation I T X rows lam err)
    (prior : ∀ w, M w ∨ Covered T M w ∨ (rows w = [] ∧ ¬ X w)) :
    priceOn I rows F - priceOn I rows X ≤
      lam * (rewardSet I (rest F (one v)) - rewardSet I X) +
        chainPrice I rows S v + (I.vertices.length : Rat) * err := by
  unfold priceOn rewardSet chainPrice
  generalize I.vertices = vs
  induction vs with
  | nil =>
    simp only [total,List.length_nil]
    grind
  | cons z vs ih =>
    have hz := payment_row p alloc prior z
    simp only [total,List.length_cons,Rat.natCast_add]
    have eq (a b c d : Rat) :
        lam * ((a+b) - (c+d)) = lam * (a-c) + lam * (b-d) := by grind
    rw [eq,Rat.add_mul]
    grind

theorem rewardSet_mono (I : Instance V) {A B : Region V} (sub : Sub A B) :
    rewardSet I A ≤ rewardSet I B := by
  unfold rewardSet
  generalize I.vertices = vs
  induction vs with
  | nil => exact Rat.le_refl
  | cons z vs ih =>
    simp only [total]
    have hz : A z → B z := fun t => sub t
    have := I.positive z
    split <;> split <;> grind

end
end Orienteering.Prune
