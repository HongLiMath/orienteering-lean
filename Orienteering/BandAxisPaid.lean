import Orienteering.BandAxisThrough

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

variable {d' : Draft (Node V m)} {ε save : Rat}

variable {cs ds : List (Column (Node V m))} {save' : Rat} {xs ys : List V}
/-- One distinguished strip can pay the error for the entire walk.
When a long edge is removed, the reason for collecting this amount
must persist on at least one side. -/
structure Area (I : Instance V) (a : V) (R : Rat) where
  marks : List V → Prop
  single : ∀ x, ¬ marks [x]
  side : ∀ {xs ys : List V} {x y : V}, 0 ≤ R →
    Strip.Limited I a R ((xs++[x])++y::ys) → 6*R < I.d a y - I.d a x →
    marks ((xs++[x])++y::ys) → marks (xs++[x]) ∨ marks (y::ys)

def peakArea (I : Instance V) (a : V) (R : Rat) : Area I a R :=
  ⟨Strip.Hit I a R,by simp [Strip.Hit,Grid.pairs],
    fun pos lim big => (Strip.midpoint pos lim big).2.2⟩

variable {area : Area I a R}



def width (I : Instance V) (m : Nat) := (subdivide I m).vertices.length + 6

def allowance (I : Instance V) (R ε : Rat) (vs : List V) (save : Rat) {a : V} (area : Area I a R) :=
  let paid := save + (vs.length:Rat)*Grid.unit I R
  0 ≤ paid ∧ (area.marks vs →
    R/4 + ε + 3*((Grid.size I:Rat)*Grid.unit I R) ≤ paid)

def Paid (I : Instance V) [DecidableEq V] (a b : V) (d : Draft V)
    (book : Book (Node V m)) (n : Nat) (R ε : Rat)
    (area : Area I a R) (lo hi : Strip.State V) (vs : List V) :=
  ∃ save k out,
    Through I ((d.makeBook I a b).network I a b) book n R ε (portId I d lo) (portId I d hi)
      (value I vs) (Strip.along (Grid.step I a) vs) (Strip.along (Grid.fee I a R) vs) save k out ∧
    out + 1 ≤ 2*vs.length ∧
    k + 1 ≤ width I m * vs.length ∧ allowance I R ε vs save area

omit [DecidableEq V] in
theorem allowance.join (pos : 0 ≤ R)
    (lim : Strip.Limited I a R ((xs++[x])++y::ys)) (big : 6*R < I.d a y - I.d a x)
    (l : allowance I R ε (xs++[x]) save area) (r : allowance I R ε (y::ys) save' area) :
    allowance I R ε ((xs++[x])++y::ys) (save+save') area := by
  unfold allowance at *
  dsimp only at *
  rw [List.length_append,Rat.natCast_add,Rat.add_mul]
  refine ⟨by grind,fun hit => ?_⟩
  rcases area.side pos lim big hit with u | v
  · have := l.2 u; grind
  have := r.2 v; grind

theorem Paid.join (pn : 0 < n) (pos : 0 ≤ R)
    (lim : Strip.Limited I a R ((xs++[x])++y::ys))
    (big : 6*R < I.d a y - I.d a x) (nd : ((xs++[x])++y::ys).Nodup)
    (l : Paid I a b d₀ book n R ε area lo (.before x y) (xs++[x]))
    (r : Paid I a b d₀ book n R ε area (.after x y) hi (y::ys)) :
    Paid I a b d₀ book n R ε area lo hi ((xs++[x])++y::ys) := by
  obtain ⟨s,k,i,p,m₁,u,t⟩ := l
  obtain ⟨s',k',j,p',m₂,u',t'⟩ := r
  have c := Through.bridge d₀ I a b x y book ε pn pos
  have g := (Through.add pn pos p c).add pn pos p'
  rw [Rat.add_zero,Rat.add_zero] at g
  refine ⟨s+s',k+1+k',i+1+j,?_,?_,?_,allowance.join pos lim big t t'⟩
  · rw [Strip.value_append I nd,Strip.along_join,Strip.along_join,
      Grid.fee,if_pos big]
    exact g
  · rw [List.length_append]; omega
  rw [List.length_append,Nat.mul_add]
  omega

end RouteTable

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
