import Orienteering.BandAxisRecurse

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


/-- Run the table from an internal state i to an internal state j.
Every original vertex of the state graph keeps its own label. -/
def code (B i j t : Nat) :=
  if t = i then 0 else if t = j then B+2 else if t ≤ B then t+1 else t+2

def read (B i j t : Nat) :=
  if t = 0 then i else if t = B+2 then j else if t ≤ B+1 then t-1 else t-2

theorem decode (B i j t : Nat) : read B i j (code B i j t) = t := by
  unfold read code
  grind

def labelsAt (L : DP.Labels V) (B i j : Nat) : DP.Labels V :=
  ⟨fun t => L.vertex (read B i j t),fun t => L.past (read B i j t)⟩

def potential (I : Instance V) (a : V) (L : DP.Labels V) (i t : Nat) :=
  I.d (L.vertex i) (L.vertex t) - I.d a (L.vertex t)

def shift (I : Instance V) (a : V) (L : DP.Labels V) (B i j : Nat) (e : DP.Arc V) : DP.Arc V :=
  {e with
    src := code B i j e.src
    dst := code B i j e.dst
    cost := e.cost + potential I a L i e.src - potential I a L i e.dst}

def between (I : Instance V) (a : V) (L : DP.Labels V) (N : Program.Network V)
    (i j : Nat) : Program.Network V := ⟨N.sink+2,N.arcs.map (shift I a L N.sink i j)⟩

theorem valid (ok : Program.Valid I a b N L) (i j : Nat) :
    Program.Valid I (L.vertex i) (L.vertex j) (between I a L N i j)
      (labelsAt L N.sink i j) := by
  refine ⟨rfl,by simp [between,labelsAt,read],?_,?_⟩
  · intro z m
    obtain ⟨f,h,rfl⟩ := List.mem_map.mp m
    have bound := ok.nodes f h
    change code N.sink i j f.dst ≤ N.sink+2
    unfold code
    grind
  intro z m
  obtain ⟨f,h,rfl⟩ := List.mem_map.mp m
  obtain ⟨tail,paid,d⟩ := ok.arcs _ h
  refine ⟨tail,paid,?_,?_,?_,?_,?_,?_,d.credit⟩
  · simpa only [shift,labelsAt,decode] using d.path
  · have := d.length
    simp only [shift,labelsAt,decode,potential]
    grind
  · simpa only [shift,labelsAt,decode] using d.keep
  · simpa only [shift,labelsAt,decode] using d.fresh
  · simpa only [shift,labelsAt,decode] using d.assign
  simpa only [shift,labelsAt,decode] using d.visit

end RouteTable

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
