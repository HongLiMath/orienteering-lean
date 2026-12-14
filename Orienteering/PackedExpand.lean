import Orienteering.PackedPath

namespace Orienteering.DP.Packed
open Growth.Meter
variable {V : Type} [DecidableEq V] {a b : V} {n m : Nat} {I : Instance V} {g : Graph V}

def row (a b : V) (p : Entry V) : Entry V := {p with path := tidy a b p.path}

def add (a b : V) (e : Arc V) (p : Entry V) : Result (Entry V) :=
  let t := shrink a b (p.path ++ e.emit)
  ⟨{push p e with path := t.out},t.work+p.path.length+10⟩

def edge (a b : V) (e : Arc V) : Arc V := { e with emit := tidy a b e.emit }

theorem add_out (a b : V) (e : Arc V) (p : Entry V) :
    (add a b (edge a b e) (row a b p)).out = row a b (push p e) := by
  simp only [add,edge,row,push,shrink_out,reduce_left,reduce_right]

def pushBound (n : Nat) := reads n (n+n)+n+10

theorem add_le (I : Instance V) (a b : V) (e : Arc V) (p : Entry V) :
    (add a b (edge a b e) (row a b p)).work ≤ pushBound I.vertices.length := by
  have h := shrink_work I a b (tidy a b p.path ++ tidy a b e.emit)
  have psize := width I a b p.path
  have esize := width I a b e.emit
  rw [List.length_append] at h
  have ub := Nat.mul_le_mul_right (I.vertices.length+6) (Nat.add_le_add psize esize)
  unfold reads at h
  simp only [add,edge,row,pushBound,reads]
  omega

def grow (a b : V) (e : Arc V) : List (Entry V) → Result (List (Entry V))
  | [] => ⟨[],1⟩
  | p::ps =>
    let t := grow a b e ps
    if p.node = e.src then
      let q := add a b e p
      ⟨q.out::t.out,t.work+q.work+4⟩
    else ⟨t.out,t.work+3⟩

theorem grow_out (a b : V) (e : Arc V) (ps : List (Entry V)) :
    (grow a b (edge a b e) (ps.map (row a b))).out =
    ((ps.filter (fun p => decide (p.node = e.src))).map (fun p => push p e)).map (row a b) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,grow,List.filter_cons]
    by_cases h : p.node = e.src
    · rw [if_pos (show (row a b p).node = (edge a b e).src from h),if_pos (decide_eq_true h)]
      simp only [List.map_cons,add_out,ih]
    rw [if_neg (show (row a b p).node ≠ (edge a b e).src from h),
        if_neg (fun h' => h (of_decide_eq_true h'))]
    exact ih

theorem grow_le (I : Instance V) (a b : V) (e : Arc V) (ps : List (Entry V)) :
    (grow a b (edge a b e) (ps.map (row a b))).work ≤
      1 + ps.length*(pushBound I.vertices.length+4) := by
  induction ps with
  | nil => simp [grow]
  | cons p ps ih =>
    rw [List.map_cons,grow,List.length_cons,Nat.succ_mul]
    have le := add_le I a b e p
    split <;> dsimp only <;> omega

end Orienteering.DP.Packed
