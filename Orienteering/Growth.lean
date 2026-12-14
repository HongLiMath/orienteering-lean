import Orienteering.Model

/-! Sections 2.2 and 3. The executable growth algorithm at one multiplier.
An event takes time and then changes the partition or the list of active
blocks. Storing the latter separately is essential at simultaneous events. -/
namespace Orienteering.Growth

variable {V W : Type} [DecidableEq V]

private def lookup (x : V) (fallback : V → W) : List (V × W) → W
  | [] => fallback x
  | (y,z) :: t => if x = y then z else lookup x fallback t

/-- Materialize each column once. A lookup scans the new table and never
evaluates an earlier column recursively. -/
@[noinline] def column (I : Instance V) (fallback f : V → W) : V → W :=
  let entries := I.vertices.map (fun v => (v, f v))
  fun x => lookup x fallback entries

@[simp] theorem column_eq (I : Instance V) (fallback f : V → W) : column I fallback f = f := by
  funext x
  have h := I.complete x
  unfold column
  generalize I.vertices = vs at h ⊢
  induction vs with
  | nil => simp at h
  | cons a vs ih =>
    simp only [List.map_cons,lookup]
    split
    · next eq => rw [eq]
    · exact ih (by simp only [List.mem_cons] at h; grind)

structure State (V : Type) where
  roots : List V
  live : List V
  rep : V → V
  fixed : V → Bool
  cash : V → Rat
  age : V → Rat

def start (I : Instance V) (A : V → Bool) (lam : Rat) : State V :=
  ⟨I.vertices,I.vertices,id,A,column I (fun _ => 0) (fun x => lam * I.w x),fun _ => 0⟩

namespace State
variable (s : State V)

def cell (x : V) := fun z => s.rep z = s.rep x
def rank := 2 * s.roots.length + s.live.length
def active (x : V) := s.rep x ∈ s.live
instance (x : V) : Decidable (s.active x) := inferInstanceAs (Decidable (s.rep x ∈ s.live))
def increase (t : Rat) (x : V) := if s.active x then t else 0
def gap (I : Instance V) (x y : V) := I.d x y - s.age x - s.age y

def advance (I : Instance V) (t : Rat) : State V :=
  { s with
    age := column I (fun _ => 0) (fun x => s.age x + s.increase t x)
    cash := column I (fun _ => 0) (fun r =>
      if r ∈ s.live ∧ s.fixed r = false then s.cash r - t else s.cash r) }

def merge (I : Instance V) (x y : V) : State V :=
  let a := s.rep x
  let b := s.rep y
  { s with
    roots := s.roots.filter (· != b)
    live := a :: s.live.filter (fun r => r != a && r != b)
    rep := column I id (fun z => if s.rep z = b then a else s.rep z)
    fixed := column I (fun _ => false) (fun r =>
      if r = a then s.fixed a || s.fixed b else s.fixed r)
    cash := column I (fun _ => 0) (fun r =>
      if r = a then s.cash a + s.cash b else s.cash r) }

def retire (x : V) : State V :=
  { s with live := s.live.filter (· != s.rep x) }

end State

inductive Event (V : Type) where
  | join (x y : V)
  | deactivate (x : V)
  deriving DecidableEq, Repr

abbrev Offer (V : Type) := Rat × Event V

/-- Already tight edges are available even if neither side is growing. -/
def link (I : Instance V) (s : State V) (x y : V) : Option (Offer V) :=
  if s.rep x = s.rep y then none
  else
    let g := s.gap I x y
    if s.active x ∧ s.active y then some (g/2,.join x y)
    else if s.active x ∨ s.active y ∨ g = 0 then some (g,.join x y)
    else none

def expiry (s : State V) (x : V) : Option (Offer V) :=
  if s.active x ∧ s.fixed (s.rep x) = false then some (s.cash (s.rep x),.deactivate x)
  else none

def offers (I : Instance V) (s : State V) :=
  I.vertices.flatMap (fun x => I.vertices.filterMap (link I s x)) ++
    I.vertices.filterMap (expiry s)

/-- The first minimum wins. All edges precede all deactivations. -/
def first : List (Offer V) → Option (Offer V)
  | [] => none
  | a :: xs =>
    match first xs with
    | none => some a
    | some b => some (if a.1 ≤ b.1 then a else b)

def next (I : Instance V) (s : State V) :=
  if s.roots.length ≤ 1 then none else first (offers I s)

def change (I : Instance V) (s : State V) : Event V → State V
  | .join x y => s.merge I x y
  | .deactivate x => s.retire x

def step (I : Instance V) (s : State V) (o : Offer V) :=
  change I (s.advance I o.1) o.2

structure Frame (V : Type) where
  before : State V
  move : Offer V

structure Record (V : Type) where
  periods : List (Frame V)
  last : State V

def simulate (I : Instance V) (s : State V) : Nat → Record V
  | 0 => ⟨[],s⟩
  | n+1 =>
    match next I s with
    | none => ⟨[],s⟩
    | some o =>
      let tail := simulate I (step I s o) n
      ⟨⟨s,o⟩ :: tail.periods,tail.last⟩

def run (I : Instance V) (A : V → Bool) (lam : Rat) :=
  simulate I (start I A lam) (3 * I.vertices.length)

def edges (r : Record V) : List (V × V) :=
  r.periods.filterMap fun f =>
    match f.move.2 with
    | .join x y => some (x,y)
    | .deactivate _ => none

def inactive (r : Record V) : List (V → Bool) :=
  r.periods.filterMap fun f =>
    match f.move.2 with
    | .join _ _ => none
    | .deactivate x => some (fun v => decide (f.before.rep v = f.before.rep x))

end Orienteering.Growth
