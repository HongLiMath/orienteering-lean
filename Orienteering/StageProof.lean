import Orienteering.Interpolation
import Orienteering.Ordinary
import Orienteering.Compile

/-! Local records for one adjacent pair of multipliers. Each interval
has two ordinary trees. A connector carries the same arc at both ends. -/
namespace Orienteering.Program
open DP
variable {V : Type} (I : Instance V)

/-- Reference excess, connector excess, reversal saving and error are
kept in the original units. The surcharge is shared by the whole stage. -/
structure Line (V : Type) where
  slot : Slot V
  reference : Rat
  connector : Rat
  saving : Rat
  error : Rat

def OrdinaryChoice (lam : Rat) (l : Line V) (e : Arc V) :=
  e ∈ l.slot.menu ∧ ∃ T G F X w b,
    Prune.Ordinary I T G F X lam w b e ∧ l.slot.target = Prune.rewardSet I X ∧
    w.original - w.gain = l.reference ∧ w.saving = l.saving ∧
    w.alpha + 2*b.groups + w.boundary + 2*w.tolerance ≤ l.error

inductive Verified (lam δ : Rat) (l : Line V) : Prop where
  | connector :
      l.slot.before = l.slot.after → l.slot.before ∈ l.slot.menu →
      l.slot.before.credit = l.slot.target → l.slot.before.cost = l.reference →
      l.connector = l.reference → l.saving = 0 → l.error = 0 → l.slot.base = l.reference →
      Verified lam δ l
  | interval :
      l.connector = 0 → l.slot.base = 2*l.reference - l.saving + l.error →
      OrdinaryChoice I lam l l.slot.before → OrdinaryChoice I lam l l.slot.after →
      Prune.Changes I l.slot lam δ l.slot.before.credit l.slot.after.credit →
      Verified lam δ l

variable {I : Instance V} {lam δ : Rat} {l : Line V}

theorem OrdinaryChoice.bound {e : Arc V} (h : OrdinaryChoice I lam l e)
    (base : l.slot.base = 2*l.reference - l.saving + l.error) :
    e ∈ l.slot.menu ∧ e.cost ≤ l.slot.base + 4*lam*(e.credit - l.slot.target) := by
  obtain ⟨m,T,G,F,X,w,b,price,q,ref,save,tol⟩ := h
  exact ⟨m,price.cost q (by grind)⟩

theorem Verified.menu (h : Verified I lam δ l) (pos : 0 ≤ lam) :
    Menu (4*lam) δ l.slot := by
  cases h with
  | connector eq m c cost _ _ _ base =>
    have bound : l.slot.before.cost ≤ l.slot.base + 4*lam*(l.slot.before.credit - l.slot.target) := by
      rw [c]
      have hz : l.slot.target - l.slot.target = 0 := by grind
      rw [hz,Rat.mul_zero,Rat.add_zero]
      grind
    exact ⟨m,eq ▸ m,bound,by rw [← eq]; exact bound,by grind,
      by rw [← eq]; exact .stop _⟩
  | interval _ base left right changes =>
    obtain ⟨a,b⟩ := left.bound base
    obtain ⟨c,d⟩ := right.bound base
    exact changes.menu pos a c b d

theorem totals {ls : List (Line V)} (valid : ∀ l ∈ ls, Verified I lam δ l) :
    base (ls.map Line.slot) =
    2*total Line.reference ls - total Line.connector ls - total Line.saving ls + total Line.error ls := by
  unfold base
  induction ls with
  | nil => simp only [List.map_nil,total]; grind
  | cons l ls ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp valid
    specialize ih rest
    simp only [List.map_cons,total]
    cases one <;> grind

def reserve (x fee R : Rat) := 2*x - fee - R/4

/-- These quantities are supplied by the strip and window estimates.
Only one surcharge occurs here, independently of the number of slots. -/
structure StageProof (I : Instance V) (N : Network V) (n : Nat)
    (q x fee R : Rat) (s : Stage V) : Prop where
  records : ∃ lam ls, 0 ≤ lam ∧ s.price = 4*lam ∧ s.slots = ls.map Line.slot ∧
    (∀ l ∈ ls, Verified I lam s.extra l) ∧
    total Line.reference ls = x ∧ total Line.connector ls = fee ∧
    R/4 + total Line.error ls + s.extra ≤ total Line.saving ls
  target : DP.target s.slots = q
  surcharge : 0 ≤ s.extra
  joins : Joins N 0 N.sink s.slots
  count : s.slots.length ≤ 2*n

theorem StageProof.priced {N : Network V} {n : Nat} {q x fee R : Rat} {s : Stage V}
    (data : StageProof I N n q x fee R s) : Priced q (reserve x fee R) s := by
  obtain ⟨lam,ls,positive,mul,slots,valid,reference,fees,paid⟩ := data.records
  refine ⟨?_,data.target,data.surcharge,?_⟩
  · rw [slots,mul]
    intro i hi
    obtain ⟨l,m,rfl⟩ := List.mem_map.mp hi
    exact (valid l m).menu positive
  · rw [slots,totals valid,reference,fees,reserve]
    grind

end Orienteering.Program
