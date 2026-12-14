import Orienteering.SeriesTrips

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

variable {b : Plan V} {W β : Rat} {L R : Discount.Gap.Slot V → Rat}
  {anchors ys zs : List V} {slot : DP.Slot V} {μ err : Rat}

namespace Restricted
variable {B X C Y : Region V} {J : Region V → Prop} {d : Frame V} {ε : Rat} {u : V}

namespace Series
open Virtual Return
variable {l r limit η τ δ : Rat} {H' H₀ H₁ ds qs : Pairs V} {us ws : V → List (Atom V)} {m n k : Nat} {js : List Job} {rs ls : List V} {hs : List (Pairs V)}

open Discount
variable {ms ns : Moves V} {a h w' : V} {e : V × V} {D₀ D₁ κ : Rat}
  {z₀ : Zone V} {ts ps₀ : List (Trip V)} {j₀ : Group V} {old new : Pairs V}

variable {e₀ : Trip V} {α : Rat} {P : Pairs V → Prop}


def spokes (h : V) (ts : List (Trip V)) :=
  ts.flatMap fun t => [(t.src,h),(h,t.dst)]

/-- Already converted trips use the hub. The suffix still follows
the original paths. The pairing is unchanged until every trip has
been converted. -/
def convert (h : V) : List (Trip V) → Moves V
  | [] => []
  | t::ts =>
    lifted (· ++ arcs ts) (redirect h t.src t.dst t.arcs) ++
    lifted ([(t.src,h),(h,t.dst)] ++ ·) (convert h ts)

omit [DecidableEq V] in
theorem convert_size (h : V) (ts : List (Trip V)) :
    (convert h ts).length = (arcs ts).length + ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [convert,List.length_append,lifted,List.length_map,redirect_size,ih,
      arcs,List.flatMap_cons,List.length_cons] at *
    omega

omit [DecidableEq V] in
theorem spokes_perm (h : V) (ts : List (Trip V)) :
    (spokes h ts).Perm (((ts.map Trip.src).map (·,h)) ++ ((ts.map Trip.dst).map (h,·))) := by
  induction ts with
  | nil => exact .nil
  | cons t ts ih =>
    simp only [spokes,List.flatMap_cons,List.map_cons,List.cons_append,List.nil_append]
    refine .cons _ ((List.Perm.cons _ ih).trans ?_)
    exact List.perm_middle.symm

omit [DecidableEq V] in
theorem common (h : V) (p : Paired qs ts) (u : Paired qs ps₀) :
    (spokes h ts).Perm (spokes h ps₀) := by
  apply (spokes_perm h ts).trans
  refine List.Perm.trans ?_ (spokes_perm h ps₀).symm
  rw [p.froms,u.froms]
  exact ((p.tos.trans u.tos.symm).map _).append_left _

theorem Trips.spokes (a : Trips A anchors z₀ ts) (hub : Hub I z₀ h κ) :
    Kept I A anchors z₀ (arcs ts) ((ts.length : Rat)*κ) (Series.spokes h ts) := by
  induction ts with
  | nil =>
    simpa only [arcs,Series.spokes,List.flatMap_nil,List.length_nil, show ((0:Nat) : Rat) = 0 from rfl,Rat.zero_mul] using a.original I
  | cons e ts ih =>
    obtain ⟨l,_,m,p,q,t,inside⟩ := a.ok e (.head _)
    have first := (hub.via e.arcs p q).kept t l m
    exact first.join (ih a.tail) (by rw [List.length_cons,Rat.natCast_add]; grind)

theorem convert_spec (a : Trips A anchors z₀ ts) (hub : Hub I z₀ h κ) :
    Through (Both I A κ (Kept I A anchors z₀ (arcs ts) ((ts.length : Rat)*κ)))
      (convert h ts) (spokes h ts) (arcs ts) := by
  induction ts with
  | nil => exact .stay _
  | cons e ts ih =>
    obtain ⟨l,r,m,p,q,t,inside⟩ := a.ok e (.head _)
    have first := redirect_spec hub r p q t inside
    have last := ih a.tail
    have n : κ + (ts.length : Rat)*κ ≤ ((e::ts).length : Rat)*κ := by
      rw [List.length_cons,Rat.natCast_add]; grind
    have s : κ + 0 ≤ ((e::ts).length : Rat)*κ := by
      have := Rat.mul_nonneg (show 0 ≤ (ts.length : Rat) from Rat.natCast_nonneg) hub.nonneg
      grind
    let P := Both I A κ (Kept I A anchors z₀ (arcs (e::ts)) (((e::ts).length : Rat)*κ))
    let via := [(e.src,h),(h,e.dst)]
    have u : Through P (lifted (· ++ arcs ts) (redirect h e.src e.dst e.arcs))
        (via ++ arcs ts) (e.arcs ++ arcs ts) := by
      apply Through.lifted first
      intro f g b
      exact ⟨b.1.right _, (b.2.1.kept t l m).join (a.tail.original I) s,
        (b.2.2.kept t l m).join (a.tail.original I) s⟩
    have w := (hub.via e.arcs p q).kept t l m
    have v : Through P (lifted (via ++ ·) (convert h ts))
        (via ++ spokes h ts) (via ++ arcs ts) := by
      apply Through.lifted last
      intro f g b
      exact ⟨b.1.left _,w.join b.2.1 n,w.join b.2.2 n⟩
    rw [convert]
    exact .trans (v.mono (fun _ u => List.mem_append.mpr (.inr u)))
      (u.mono (fun _ e => List.mem_append.mpr (.inl e)))


end Series

end Restricted

end Orienteering.Growth.Completion
