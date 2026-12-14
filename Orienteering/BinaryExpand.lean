import Orienteering.BinaryGather

namespace Orienteering.Binary

open Bits
variable {V : Type} {k n m i j d : Nat} {x y : Row V} {p q : DP.Entry V}
  {rs : List (Row V)} {ps : List (DP.Entry V)} {e : DP.Arc V} {z : Arc V}
  {es : List (DP.Arc V)} {zs : List (Arc V)} {g : DP.Graph V}


/-- Copy the old prefix and add the old (bounded) unary counter to
the new arc's units. -/
def push (k : Nat) (x : Row V) (z : Arc V) : Eval (Row V) :=
  let u := radd (k+1) x.credit z.credit
  ⟨⟨z.dst,z.units+x.units,x.path++z.emit,u.out⟩,u.work+4*(x.path.length+x.units+2)⟩

theorem push_correct (h : Matches k x p) (a : Edge k z e)
    (l : Size k (DP.push p e).credit) : Matches k (push k x z).out (DP.push p e) := by
  refine ⟨a.dst,?_,?_,?_,l⟩
  · simp only [push,DP.push,h.units,a.units,Nat.add_comm]
  · simp only [push,DP.push,h.path,a.emit]
  · simp only [push,DP.push]
    exact radd_correct (h.credit.fits h.fits) (a.credit.fits a.fits) h.credit a.credit

def grow (k : Nat) (z : Arc V) : List (Row V) → Eval (List (Row V))
  | [] => ⟨[],1⟩
  | x::xs =>
    let test := sameIndex x.node z.src
    let t := grow k z xs
    if test.out then
      let u := push k x z
      ⟨u.out::t.out,t.work+test.work+u.work+6⟩
    else ⟨t.out,t.work+test.work+4⟩

def pushed (e : DP.Arc V) (ps : List (DP.Entry V)) :=
  (ps.filter (fun p => decide (p.node = e.src))).map (fun p => DP.push p e)

theorem grow_correct (a : Edge k z e) (h : Paired (Matches k) rs ps)
    (l : ∀ p ∈ pushed e ps, Size k p.credit) :
    Paired (Matches k) (grow k z rs).out (pushed e ps) := by
  induction h with
  | nil => exact .nil
  | @cons x p xs ps u t ih =>
    have test : (sameIndex x.node z.src).out = true ↔ p.node = e.src := by
      rw [(same_spec ..).1,u.node,a.src]
    by_cases m : p.node = e.src
    · have eq : pushed e (p::ps) = DP.push p e :: pushed e ps := by simp [pushed,m]
      rw [eq] at l ⊢
      obtain ⟨le,tail⟩ := List.forall_mem_cons.mp l
      rw [grow,if_pos (test.mpr m)]
      exact .cons (push_correct u a le) (ih tail)
    · have eq : pushed e (p::ps) = pushed e ps := by simp [pushed,m]
      rw [eq] at l ⊢
      rw [grow,if_neg (mt test.mp m)]
      exact ih l

def expand (k : Nat) (z : Arc V) (rs : List (Row V)) : Eval (List (Row V)) :=
  let y := grow k z rs
  ⟨rs++y.out,y.work+4*rs.length+3⟩

theorem expand_correct (a : Edge k z e) (h : Paired (Matches k) rs ps)
    (l : ∀ p ∈ DP.expand e ps, EntrySize k p) :
    Paired (Matches k) (expand k z rs).out (DP.expand e ps) :=
  h.append (grow_correct a h (fun p m => (l p (List.mem_append_right _ m)).1))

end Orienteering.Binary
