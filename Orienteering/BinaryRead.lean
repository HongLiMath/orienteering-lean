import Orienteering.BinaryCost
import Orienteering.BitsProfileRun

namespace Orienteering.Binary

open Bits
variable {V X : Type} {I : Instance V} {N H k n b j : Nat} {B : Rat}
  {a s t : V} {xs ys : List V} {ps : List (List V)}


def zero : Fraction := ⟨⟨false,[]⟩,[true]⟩

theorem zero_rep : Represents zero 0 := ⟨rfl,rfl⟩

/-- Explicit tables. A lookup pays for a linear scan and comparisons
of keys of up to two vertex indices. The counter k bounds the length
of the input table and hence the bit width of a vertex index. -/
def lookup [DecidableEq X] (k : Nat) (x : X) : List (X × Fraction) → Eval Fraction
  | [] => ⟨zero,2⟩
  | (u,v)::xs =>
    if x = u then ⟨v,4*(k+1)⟩ else
      let t := lookup k x xs
      ⟨t.out,t.work + 4*(k+1)⟩

theorem lookup_work [DecidableEq X] (k : Nat) (x : X) (ds : List (X × Fraction)) :
    (lookup k x ds).work ≤ ds.length*(4*(k+1))+2 := by
  induction ds with
  | nil => simp [lookup]
  | cons v vs ih =>
    obtain ⟨y,z⟩ := v
    rw [lookup,List.length_cons,Nat.succ_mul vs.length]
    split <;> dsimp only <;> omega

theorem lookup_map [DecidableEq X] {x : X} {us : List X}
    (k : Nat) (f : X → Fraction) (m : x ∈ us) :
    (lookup k x (us.map fun y => (y,f y))).out = f x := by
  induction us with
  | nil => exact False.elim (List.not_mem_nil m)
  | cons y ys ih =>
    rw [List.map_cons,lookup]
    split
    next h => subst y; rfl
    next h => exact ih ((List.mem_cons.mp m).resolve_left h)

structure Tables (V : Type) where
  vertices : List V
  dist : List ((V × V) × Fraction)
  prize : List (V × Fraction)
  budget : Fraction

def pairs (vs : List V) := vs.flatMap fun x => vs.map (fun y => (x,y))

theorem pair_count (vs ws : List V) :
    (vs.flatMap fun x => ws.map (fun y => (x,y))).length = vs.length*ws.length := by
  induction vs with
  | nil => simp
  | cons x vs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]
    omega

def tables (I : Instance V) (B : Rat) (k : Nat) : Tables V :=
  ⟨I.vertices,
   (pairs I.vertices).map (fun z => (z,input k (I.d z.1 z.2))),
   I.vertices.map (fun x => (x,input k (I.w x))),input k B⟩

variable [DecidableEq V] {T : Tables V}

structure Data (k : Nat) (T : Tables V) (I : Instance V) (B : Rat) : Prop where
  size : I.vertices.length ≤ k
  raw : Raw k I
  budget : Size k B
  vertices : T.vertices = I.vertices
  dist_len : T.dist.length ≤ k*k
  prize_len : T.prize.length ≤ k
  dist : ∀ x y, Represents (lookup k (x,y) T.dist).out (I.d x y)
  prize : ∀ x, Represents (lookup k x T.prize).out (I.w x)
  money : Represents T.budget B

theorem tables_data (h : Raw k I) (w : Size k B) (e : I.vertices.length ≤ k) :
    Data k (tables I B k) I B := by
  refine ⟨e,h,w,rfl,?_,?_,?_,?_,input_correct w⟩
  · simp only [tables,List.length_map,pairs,pair_count]
    exact Nat.mul_le_mul e e
  · simp only [tables,List.length_map,e]
  · intro x y
    have u : (x,y) ∈ pairs I.vertices := List.mem_flatMap.mpr
      ⟨x,I.complete x,List.mem_map.mpr ⟨y,I.complete y,rfl⟩⟩
    simp only [tables,lookup_map _ _ u]
    exact input_correct (h.dist ..)
  · intro x
    simp only [tables,lookup_map _ _ (I.complete x)]
    exact input_correct (h.prize x)

end Orienteering.Binary
