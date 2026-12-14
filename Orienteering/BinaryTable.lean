import Orienteering.BinaryExpand

namespace Orienteering.Binary

open Bits
variable {V : Type} {k n m i j d : Nat} {x y : Row V} {p q : DP.Entry V}
  {rs : List (Row V)} {ps : List (DP.Entry V)} {e : DP.Arc V} {z : Arc V}
  {es : List (DP.Arc V)} {zs : List (Arc V)} {g : DP.Graph V}


def start (a : Fraction) : Row V := ⟨0,0,[],a⟩

def table (k : Nat) (a : Fraction) (us : List DP.Key) : List (Arc V) → Eval (List (Row V))
  | [] => ⟨[start a],4⟩
  | z::zs =>
    let p := table k a us zs
    let r := expand k z p.out
    let s := gather k r.out us
    ⟨s.out,p.work+r.work+s.work+6⟩

theorem start_correct {a : Fraction} (h : Represents a g.initial) (b : TableEntries k g) :
    Matches k (start a) (DP.start g) := by
  have f := b.1 [] (List.nil_subset _) (Nat.zero_le _) (DP.start g) List.mem_cons_self
  exact ⟨rfl,rfl,rfl,h,f.1⟩

theorem table_correct {a : Fraction} (p : Represents a g.initial) (b : TableEntries k g)
    (h : Paired (Edge k) zs es) (sub : es.Sublist g.edges) :
    Paired (Matches k) (table k a (DP.keys g) zs).out (DP.table g es) := by
  induction h with
  | nil => exact .cons (start_correct p b) .nil
  | @cons z e zs es u _ ih =>
    have l : es.Sublist g.edges := (List.Sublist.cons e (List.Sublist.refl es)).trans sub
    have old := ih l
    have w := expand_correct u old (b.2 e es sub.subset sub.length_le)
    simp only [table,DP.table,DP.trim]
    exact gather_correct w _

structure Board (V : Type) where
  sink : Nat
  cap : Nat
  initial : Fraction
  arcs : List (Arc V)

structure Copy (k : Nat) (d : Board V) (g : DP.Graph V) : Prop where
  sink : d.sink = g.sink
  cap : d.cap = g.cap
  initial : Represents d.initial g.initial
  arcs : Paired (Edge k) d.arcs g.edges

def boardCost (s c : Nat) := 16*((s+1)*(c+1)+s+c+1)

def run (k : Nat) (d : Board V) : Eval (List (Row V)) :=
  let p := table k d.initial (boardKeys d.sink d.cap) d.arcs
  let z := gather k p.out (finalKeys d.sink d.cap)
  ⟨z.out,p.work+z.work+boardCost d.sink d.cap+8⟩

theorem run_correct {d : Board V} (c : Copy k d g) (b : TableEntries k g) :
    Paired (Matches k) (run k d).out (DP.sinkRows g) := by
  have h := table_correct c.initial b c.arcs (List.Sublist.refl _)
  simp only [run,finalKeys,c.sink,c.cap]
  have u := gather_correct h (finalKeys g.sink g.cap)
  rw [finalKeys,DP.Packed.with_node] at u
  exact u

end Orienteering.Binary
