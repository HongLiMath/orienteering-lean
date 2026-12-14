import Orienteering.PackedExpand

namespace Orienteering.DP.Packed
open Growth.Meter
variable {V : Type} [DecidableEq V] {a b : V} {n m : Nat} {I : Instance V} {g : Graph V}

/-- The comparison on credit breaks ties in favor of the first row. -/
def select (k : Key) : List (Entry V) → Result (Option (Entry V))
  | [] => ⟨none,1⟩
  | p::ps =>
    let t := select k ps
    let out := if key p = k then
        match t.out with
        | none => some p
        | some q => if q.credit ≤ p.credit then some p else some q
      else t.out
    ⟨out,t.work+8⟩

theorem select_out (a b : V) (k : Key) (ps : List (Entry V)) :
    (select k (ps.map (row a b))).out = (choose k ps).map (row a b) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,select,ih,choose]
    rw [show key (row a b p) = key p from rfl]
    split
    · cases choose k ps with
      | none => rfl
      | some q =>
        simp only [Option.map_some]
        rw [show (row a b q).credit = q.credit from rfl,show (row a b p).credit = p.credit from rfl]
        split <;> rfl
    rfl

omit [DecidableEq V] in
theorem select_work (k : Key) (ps : List (Entry V)) :
    (select k ps).work = 1+ps.length*8 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [select,List.length_cons,ih]; omega

def gather (ps : List (Entry V)) : List Key → Result (List (Entry V))
  | [] => ⟨[],1⟩
  | k::ks =>
    let t := gather ps ks
    let q := select k ps
    let out := match q.out with
      | some p => p::t.out
      | none => t.out
    ⟨out,t.work+q.work+4⟩

theorem gather_out (a b : V) (ps : List (Entry V)) (ks : List Key) :
    (gather (ps.map (row a b)) ks).out = (ks.filterMap (fun k => choose k ps)).map (row a b) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [gather,ih,select_out,List.filterMap_cons]
    cases choose k ps <;> rfl

omit [DecidableEq V] in
theorem gather_work (ps : List (Entry V)) (ks : List Key) :
    (gather ps ks).work = 1+ks.length*(5+ps.length*8) := by
  induction ks with
  | nil => simp [gather]
  | cons k ks ih =>
    simp only [gather,List.length_cons,select_work,ih,Nat.succ_mul]
    omega

end Orienteering.DP.Packed
