import Orienteering.BandAxisRealize

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace RouteTable
open Program
variable {N : Program.Network V} {L : DP.Labels V} {i j t₁ t₂ : Nat} {b : V}
  {e : DP.Arc V} {l : DP.Labels V} {ss : List (DP.Slot V)}
  {arcs : List (DP.Arc V)} {P : DP.Graph V} {entry : DP.Entry V} {R h : Rat}

variable {D : DP.Labels (Node V m)} {net : Program.Network (Node V m)}
  {menu : List (DP.Slot (Node V m))} {chosen : List (DP.Arc (Node V m))}
  {cols : List (Column (Node V m))} {ref fee price₁ price₂ : Rat}
  {book : Book (Node V m)} {lo hi : Strip.State V}

variable {q q' w w' price price' ref' fee' : Rat} {p : Nat}
  {arc : DP.Arc V} {menu₁ menu₂ : List (DP.Slot V)}

variable {c : Parameters} {g β ρ : Rat} {nn : 0 ≤ β} {d₀ : Draft V}
  {o : List V} {BK : Book V}


def up (m : Nat) : Strip.State V → Strip.State (Node V m)
  | .start => .start
  | .finish => .finish
  | .before x y => .before (.inl x) (.inl y)
  | .after x y => .after (.inl x) (.inl y)

omit [DecidableEq V] in
theorem up_loc (a b : V) (lo : Strip.State V) (m : Nat) :
    Strip.loc (.inl a) (.inl b) (up m lo) = .inl (Strip.loc a b lo) := by
  cases lo <;> rfl

omit [DecidableEq V] in
theorem up_past (I : Instance V) (a v : V) (lo : Strip.State V) (m : Nat) :
    Sum.inl v ∈ Strip.past (subdivide I m) (.inl a) (up m lo) ↔ v ∈ Strip.past I a lo := by
  cases lo <;> simp [Strip.past,up,Strip.side_iff,Strip.leftOf,I.complete,
    (subdivide I m).complete,Refine.original]

def inner (c : Parameters) (I : Instance V) (a b : V) (m : Nat)
    (g β ρ : Rat) (nn : 0 ≤ β) : Draft (Node V m) :=
  let J := subdivide I m
  let B := build c J (.inl a) (.inl b) g β ρ nn
  ⟨extraPorts c J (.inl a) g β ρ nn,[],B.queries,B.limit,B.mesh,B.times⟩

theorem inner_book (c : Parameters) (I : Instance V) (a b : V) (m : Nat)
    (g ρ : Rat) (nn : 0 ≤ β) :
    (inner c I a b m g β ρ nn).makeBook (subdivide I m) (.inl a) (.inl b) =
      build c (subdivide I m) (.inl a) (.inl b) g β ρ nn := rfl

def recovered (I : Instance V) (a b : V) (d : Draft (Node V m))
    (n : Nat) (h : Rat) (lo hi : Strip.State V) :=
  let J := subdivide I m
  let B := d.makeBook J (.inl a) (.inl b)
  originalWalks I a (B.states J (.inl a) (.inl b)) (B.network J (.inl a) (.inl b))
    (portId J d (up m lo)) (portId J d (up m hi)) n h

def outer (I : Instance V) (a b : V) (d : Draft (Node V m)) (n : Nat) (h : Rat) :
    Draft V :=
  let extra := (Strip.states I).flatMap fun lo =>
    (Strip.states I).flatMap fun hi =>
      (recovered I a b d n h lo hi).map fun p =>
        Proposal.mk (index I [] lo) (index I [] hi) (.walk (Strip.loc a b hi) p)
  ⟨[],extra,[],0,0,0⟩

end RouteTable

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
