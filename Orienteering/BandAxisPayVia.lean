import Orienteering.BandAxisAtom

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


variable {R' : Rat}

omit [DecidableEq V] in
theorem refined_route (x y : V) (o : List V) (m : Nat) :
    refined m (route x y o) = route (.inl x) (.inl y) (via m x y o) := by
  rw [route,refined,expand_via]; rfl

theorem funded_via (d' : Draft (Node V m)) (pn : width I m ≤ n)
    (src : Strip.loc a b lo = x) (dst : Strip.loc a b hi = y)
    (ok : Strip.Inside I a lo hi (route x y o))
    (orig : WithinStrip I a R x y o) (pos : 0 ≤ R)
    (noFee : Strip.along (Grid.fee (subdivide I m) (.inl a) R')
      (refined m (route x y o)) = 0)
    (margin : allowance I R ε (route x y o) save area)
    (p : let J := subdivide I m
         let vs := refined m (route x y o)
         Portion J (.inl a) (.inl b) (tab I a b d') R' ε
           (portId J d' (up m lo)) (portId J d' (up m hi)) vs save vs.length) :
    funded I a b d' n R ε area lo hi (route x y o) := by
  let J := subdivide I m
  let vs := refined m (route x y o)
  have count : vs.length ≤ J.vertices.length :=
    nodup_bound _ _ (refined_once m orig.once).1 (fun _ _ => J.complete _)
  have le : vs.length+1 ≤ width I m := by unfold width; unfold J at count; omega
  have pn' : 0 < n := by omega
  have hit := ok x (.head _)
  have u := p.2
  unfold tab at u
  rw [port_node,up_loc,dst] at u
  rw [refined_route] at u noFee
  have ends := (Strip.route_ends (.inl x) (.inl y) (via m x y o)).2
  rw [along_last _ ends,along_last _ ends,self_step,self_fee,Rat.add_zero,Rat.add_zero,
    noFee,along_step,via_length,Refine.original,Refine.original] at u
  change Bundle _ _ _ _ _ _ _ (reward J (.inl x) (.inl y) (via m x y o)) _ _ _ _ at u
  unfold J at u
  rw [via_reward,← refined_route] at u
  apply pay d' o pn' pos (K := vs.length) (by omega) (past_pair hit) hit src dst rfl
    (along_step ..) (Strip.small_bound pos orig.limited orig.small).1 _ margin u
  · exact (along_step ..).symm
  exact Nat.le_trans le (Nat.le_mul_of_pos_right _ (by simp [route]))

end RouteTable

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
