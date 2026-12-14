import Orienteering.ByRecords

namespace Orienteering.Program.Parallel

open DP
variable {V : Type} {I : Instance V} {a b : V} {f : Nat → Nat}
    {s : Slot V} {e : Arc V} {l : Line V} {lam δ q x fee R : Rat}
    {slots : List (Slot V)} {z : Stage V} {ss : List (Stage V)}
    {N M : Network V} {i j n : Nat}

def arc (f : Nat → Nat) (e : Arc V) := {e with src := f e.src, dst := f e.dst}

def slot (f : Nat → Nat) (s : Slot V) : Slot V :=
  {s with before := arc f s.before, after := arc f s.after, menu := s.menu.map (arc f)}

def line (f : Nat → Nat) (l : Line V) := {l with slot := slot f l.slot}

def stage (f : Nat → Nat) (z : Stage V) := {z with slots := z.slots.map (slot f)}

theorem member (f : Nat → Nat) (m : e ∈ s.menu) : arc f e ∈ (slot f s).menu :=
  List.mem_map.mpr ⟨e,m,rfl⟩

/-- A change of state numbers preserves the whole interpolation trace. -/
theorem changes (f : Nat → Nat) {u v : Rat} (c : Prune.Changes I s lam δ u v) :
    Prune.Changes I (slot f s) lam δ u v := by
  induction c with
  | down h => exact .down h
  | join _ _ l r => exact .join l r
  | up tr eq rows low high =>
    refine .up tr eq ?_ low high
    intro z m S point
    obtain ⟨e,me,credit,w,b,d,price⟩ := rows z m S point
    exact ⟨arc f e,member f me,credit,w,b,
      ⟨d.alloc,d.prior,d.periods,d.active,d.leaf,d.claimed,d.edges,d.early,d.comparison,
        d.truncation,d.time,d.tolerance,d.gaps,d.routing⟩,price⟩

theorem ordinary (f : Nat → Nat) (ok : OrdinaryChoice I lam l e) :
    OrdinaryChoice I lam (line f l) (arc f e) := by
  obtain ⟨me,T,G,F,X,w,b,d,rest⟩ := ok
  exact ⟨member f me,T,G,F,X,w,b,⟨d.tree,d.stable,d.alloc,d.prior,d.periods,d.active,d.claimed,
    d.edges,d.early,d.comparison,d.endpoints,d.tolerance,d.credit,d.gaps,d.routing⟩,rest⟩

theorem verified (f : Nat → Nat) (ok : Verified I lam δ l) :
    Verified I lam δ (line f l) := by
  cases ok with
  | connector eq m a b c d g h =>
    exact .connector (congrArg (arc f) eq) (member f m) a b c d g h
  | interval a b left right c =>
    exact .interval a b (ordinary f left) (ordinary f right) (changes f c)

end Orienteering.Program.Parallel
