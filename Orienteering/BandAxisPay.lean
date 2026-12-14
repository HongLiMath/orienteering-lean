import Orienteering.BandAxisPaid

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
variable {area : Area I a R}


def tab (I : Instance V) (a b : V) (d : Draft (Node V m)) :=
  d.makeBook (subdivide I m) (.inl a) (.inl b)

def funded (I : Instance V) [DecidableEq V] (a b : V) (d : Draft (Node V m))
    (n : Nat) (R ε : Rat) :=
  Paid I a b (outer I a b d n R) (tab I a b d) n R ε

/-- The reference cost and the target in this statement are already
in the original units. They refer to the same comparison walk. -/
theorem pay (d' : Draft (Node V m)) (o : List V)
    (pn : 0 < n) (pos : 0 ≤ R) (size : K ≤ 2*n)
    (sub : Strip.past I a lo ⊆ Strip.past I a hi)
    (inside : x ∉ Strip.past I a lo ∧ x ∈ Strip.past I a hi)
    (src : Strip.loc a b lo = x) (dst : Strip.loc a b hi = y)
    (quota : value I vs = reward I x y o)
    (cost : Strip.along (Grid.step I a) vs = length I x y o - (I.d a y - I.d a x))
    (noFee : Strip.along (Grid.fee I a R) vs = 0)
    (cnt : K+1 ≤ width I m * vs.length) (margin : allowance I R ε vs save area)
    (bundle : let J := subdivide I m
              Bundle J (.inl a) (.inl b) (tab I a b d') ε
                (portId J d' (up m lo)) (portId J d' (up m hi))
                (value I vs) ref 0 save K)
    (eq : ref = Strip.along (Grid.step I a) vs) :
    funded I a b d' n R ε area lo hi vs := by
  have nz : 1 ≤ vs.length := by
    cases vs with
    | nil => simp at cnt
    | cons => simp
  refine ⟨save,K,1,?_,by omega,cnt,margin⟩
  obtain ⟨cs,path,coh,q,le,sz⟩ := bundle
  rw [noFee]
  refine ⟨cs,?_,coh,q,by rw [← eq]; exact le,sz⟩
  rw [cost]
  exact realize_strip d' pn pos (Nat.le_trans sz size) sub inside src dst (q.trans quota) path

omit [DecidableEq V] in
theorem past_pair (hit : x ∉ Strip.past I a lo ∧ x ∈ Strip.past I a hi) :
    Strip.past I a lo ⊆ Strip.past I a hi := by
  cases hi with
  | start => exact (List.not_mem_nil hit.2).elim
  | finish => exact fun _ _ => I.complete _
  | before _ _ | after _ _ => exact Strip.nested I x hit.1 hit.2

omit [DecidableEq V] in
theorem up_inside (hit : x ∉ Strip.past I a lo ∧ x ∈ Strip.past I a hi) (m : Nat) :
    Sum.inl x ∉ Strip.past (subdivide I m) (.inl a) (up m lo) ∧
      Sum.inl x ∈ Strip.past (subdivide I m) (.inl a) (up m hi) := by
  rw [up_past,up_past]; exact hit

end RouteTable

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
