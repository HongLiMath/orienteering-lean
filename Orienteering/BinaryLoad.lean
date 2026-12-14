import Orienteering.BinaryRunPoly

namespace Orienteering.Binary

open Bits
variable {V : Type} {k n m i j d : Nat} {x y : Row V} {p q : DP.Entry V}
  {rs : List (Row V)} {ps : List (DP.Entry V)} {e : DP.Arc V} {z : Arc V}
  {es : List (DP.Arc V)} {zs : List (Arc V)} {g : DP.Graph V}


/-- Encoding reads the numerator and denominator bits of a stored
label. The DP never needs to recover its original exact cost. -/
def loadArc (k : Nat) (e : DP.Arc V) : Arc V :=
  ⟨e.src,e.dst,e.units,e.emit,input k e.credit⟩

def readArcs (k : Nat) : List (DP.Arc V) → Eval (List (Arc V))
  | [] => ⟨[],1⟩
  | e::es =>
    let t := readArcs k es
    ⟨loadArc k e::t.out,t.work+16*(k+1)⟩

def load (k : Nat) (g : DP.Graph V) : Eval (Board V) :=
  let z := readArcs k g.edges
  ⟨⟨g.sink,g.cap,input k g.initial,z.out⟩,z.work+16*(k+1)⟩

def loadCost (k n : Nat) := n*(16*(k+1))+1+16*(k+1)

theorem readArcs_work (k : Nat) (es : List (DP.Arc V)) :
    (readArcs k es).work = es.length*(16*(k+1))+1 := by
  induction es with
  | nil => simp [readArcs]
  | cons e es ih =>
    simp only [readArcs,ih,List.length_cons,Nat.succ_mul es.length]
    omega

theorem readArcs_correct (h : ∀ e ∈ es, Size k e.credit) :
    Paired (Edge k) (readArcs k es).out es := by
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    obtain ⟨p,q⟩ := List.forall_mem_cons.mp h
    exact .cons ⟨rfl,rfl,rfl,rfl,input_correct p,p⟩ (ih q)

structure Limits (k n : Nat) (g : DP.Graph V) : Prop where
  room : Room n g
  scores : ∀ e ∈ g.edges, Size k e.credit
  entries : TableEntries k g

theorem Limits.load (h : Limits k n g) : Copy k (Binary.load k g).out g := by
  have a := h.entries.1 [] (List.nil_subset _) (Nat.zero_le _) (DP.start g) List.mem_cons_self
  have p : Size k g.initial := a.1
  exact ⟨rfl,rfl,input_correct p,readArcs_correct h.scores⟩

theorem Limits.load_work (h : Limits k n g) : (Binary.load k g).work ≤ loadCost k n := by
  simp only [Binary.load,readArcs_work,loadCost]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ h.room.length) 1) _

theorem Limits.mono (h : Limits k n g) (a : k ≤ i) (b : n ≤ j) : Limits i j g := by
  have r := h.room
  exact ⟨⟨Nat.le_trans r.sink b,Nat.le_trans r.cap b,Nat.le_trans r.length b,
    fun e m => Nat.le_trans (r.emit e m) b⟩,fun e m => (h.scores e m).mono a,
      h.entries.mono a⟩

end Orienteering.Binary
