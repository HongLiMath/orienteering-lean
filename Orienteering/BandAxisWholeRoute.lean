import Orienteering.BandAxisUncut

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


/-- Restrict the geometric argument to contiguous portions of the
comparison walk. In particular, a sampling bound is only needed there. -/
def Offers (I : Instance V) [DecidableEq V] (a b : V) (d : Draft (Node V m))
    (n : Nat) (R ε : Rat) (area : Area I a R) (us : List V) :=
  ∀ (lo hi : Strip.State V) x y o, List.IsInfix (route x y o) us →
    Isolated I a R us (route x y o) → Strip.loc a b lo = x → Strip.loc a b hi = y → WithinStrip I a R x y o →
      Strip.Inside I a lo hi (route x y o) → funded I a b d n R ε area lo hi (route x y o)

theorem Offers.full (serves : Offers I a b d' n R ε area us) (pn : 0 < n) (pos : 0 ≤ R)
    (ed : Strip.Ends (Strip.loc a b lo) (Strip.loc a b hi) vs) (nd : vs.Nodup)
    (lim : Strip.Limited I a R vs) (inside : Strip.Inside I a lo hi vs)
    (part : List.IsInfix vs us) (isol : Isolated I a R us vs) : funded I a b d' n R ε area lo hi vs := by
  induction hk : vs.length using Nat.strongRecOn generalizing vs lo hi with
  | ind k ih =>
    rcases Strip.split_or_small I a R vs with sm | ⟨xs,x,y,ys,rfl,big⟩
    · obtain ⟨tail,rfl⟩ := ed.1
      cases tail with
      | nil => exact funded_single d' pn pos ed inside
      | cons w ws =>
        obtain ⟨o,h⟩ := Strip.end_cons ed.2
        rw [h] at nd lim sm inside part isol ⊢
        exact serves lo hi _ _ o part isol rfl rfl ⟨nd,lim,sm⟩ inside
    obtain ⟨le,re⟩ := Strip.restrict_ends ed
    obtain ⟨lnd,rnd,_⟩ := List.nodup_append.mp nd
    obtain ⟨pre,post,_⟩ := Strip.midpoint (by grind) lim big
    have left : Strip.Inside I a lo (.before x y) (xs++[x]) := by
      intro v m
      exact ⟨(inside v (List.mem_append.mpr (.inl m))).1,(Strip.side_iff I a x y v).mpr (pre v m)⟩
    have right : Strip.Inside I a (.after x y) hi (y::ys) := by
      intro v m
      exact ⟨fun hv => post v m ((Strip.side_iff I a x y v).mp hv),
        (inside v (List.mem_append.mpr (.inr m))).2⟩
    have lk : (xs++[x]).length < k := by simp only [List.length_append,List.length_cons] at hk ⊢; omega
    have rk : (y::ys).length < k := by simp only [List.length_append,List.length_cons] at hk ⊢; omega
    have L := ih _ lk (lo := lo) (hi := .before x y) le lnd (Strip.limit_left lim) left (List.infix_append_left.trans part) (isol.both nd big).1 rfl
    have U := ih _ rk (lo := .after x y) (hi := hi) re rnd (Strip.limit_right lim) right (List.infix_append_right.trans part) (isol.both nd big).2 rfl
    exact Paid.join pn pos lim big nd L U

end RouteTable

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
