import Orienteering.BinarySnapshot

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y : Rat} {p q : Fraction}
    {s : State V} {a u v : V} {vs : List V} {A : V → Bool}
    {e : Event V} {o : Growth.Offer V}

variable {r : Snapshot V} {flags : List V}


structure Flags (k : Nat) (vs : List V) (A : V → Bool) : Prop where
  len : vs.length ≤ k
  test : ∀ v, (v ∈ vs) ↔ A v = true

omit [DecidableEq V] in
theorem flags_list (h : I.vertices.length ≤ k) (A : V → Bool) :
    Flags k (I.vertices.filter A) A :=
  ⟨Nat.le_trans (List.length_filter_le ..) h,fun v => by simp [I.complete]⟩

def deposit (T : Tables V) (k j : Nat) (flags : List V) (p : Fraction) (v : V) :=
  let a := lookup k v T.prize
  let b := rmul (j+k+1) p a.out
  let c := occurs k v flags
  (⟨Cell.mk v c.out b.out zero,a.work+b.work+c.work+8⟩ : Eval _)

def depositCost (k j : Nat) :=
  readCost k + mulCost (j+k+1) + findCost k + 8

theorem deposit_spec (h : Data k T I B) (a : Flags k flags A) (hp : Holds j p x) (v : V) :
    Describes (deposit T k j flags p v).out (Growth.start I A x) v ∧
    (deposit T k j flags p v).work ≤ depositCost k j := by
  have d : Holds k (lookup k v T.prize).out (I.w v) := ⟨h.prize _,h.raw.prize _⟩
  have z := hp.mul d (Nat.le_refl _)
  have e : (occurs k v flags).out = A v := Bool.eq_iff_iff.mpr ((occurs_iff ..).trans (a.test v))
  have u : (lookup k v T.prize).work ≤ readCost k := Nat.le_trans (lookup_work ..)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_trans h.prize_len (Nat.le_add_left ..))) _)
  simp only [deposit,Growth.start,column_eq]
  exact ⟨⟨rfl,e,z.rep,zero_rep⟩,Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add u (rmul_work ..)) (inList_work v a.len)) _⟩

def seedState (T : Tables V) (k j : Nat) (flags : List V) (p : Fraction) :=
  fill T.vertices T.vertices T.vertices (deposit T k j flags p)

theorem initialize_spec (h : Data k T I B) (a : Flags k flags A) (hp : Holds j p x) :
    let z := seedState T k j flags p
    View I z.out (Growth.start I A x) ∧ z.work ≤ fillCost k (depositCost k j) := by
  simp only [seedState,h.vertices]
  exact ⟨fill_view I (Growth.start I A x) (fun v => (deposit_spec h a hp v).1),
    fill_work _ _ h.size (fun v => (deposit_spec h a hp v).2)⟩

/-- A scan can read a row, test membership in an active list or filter
one of the two lists of representatives. Each key has at most k bits. -/
def scan (k : Nat) (r : Snapshot V) :=
  32*(k+1)*(r.cells.length+r.live.length+r.roots.length+1)

def scanCost (k w : Nat) := 32*(k+1)*(k+w+w+1)

theorem View.scan_work (a : View I r s) (h : Data k T I B) (f : Bound w s) :
    scan k r ≤ scanCost k w := by
  simp only [scan,scanCost,a.size,a.live,a.roots]
  exact Nat.mul_le_mul_left _ (Nat.succ_le_succ
    (Nat.add_le_add (Nat.add_le_add h.size f.live) f.roots))

end Forest

end Orienteering.Binary
