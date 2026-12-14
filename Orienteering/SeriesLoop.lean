import Orienteering.SeriesExpand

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

variable {bs₀ cs : List (Discount.Block V)} {c₀ : Discount.Block V} {jobs : List (Group V)}
  {sol alt : Group V → List (Trip V)} {walks : Group V → Pairs V} {p₀ : Nat}

variable {amount : Group V → Rat} {other : List (Group V)} {rng : Group V → V}

variable {gs₀ : List (Gap.Slot V)} {x₀ y₀ : V} {devs links : Pairs V} {R₀ ρ : Rat}

variable {d₀ : Layout V} {g₀ : Gap.Slot V}

namespace Loops
open Classical
variable {K U₀ : Pairs V} {φ : Pairs V → Rat} {limit₀ excess₀ : Rat} {z₁ : Trip V} {rings : List (Trip V)}


/-- A closed walk starts at a permanent representative. All
temporary return edges stay within the same set. -/
structure Loop (I : Instance V) (A : V → Bool) (anchors : List V) (Z : Region V)
    (κ : Rat) (z : Trip V) : Prop where
  fixed : A z.src
  mem : z.src ∈ anchors
  start : Z z.src
  closed : z.dst = z.src
  piece : Piece I Z z.src z.src κ z.arcs

structure Extra (I : Instance V) (A : V → Bool) (anchors : List V) (Z : Region V)
    (H : Pairs V) : Prop where
  net : ∀ v, total (divergence v) H = 0
  paths : Rooted I A anchors H
  inside : ∀ e ∈ H, Z e.1 ∧ Z e.2

theorem Extra.nil (I : Instance V) (A : V → Bool) (anchors : List V) (Z : Region V) :
    Extra I A anchors Z [] := ⟨fun _ => rfl,by simp [Rooted,onPath],by simp⟩

theorem Extra.join (a : Extra I A anchors Z H) (b : Extra I A anchors Z K) :
    Extra I A anchors Z (H ++ K) := by
  refine ⟨?_,a.paths.join b.paths,?_⟩
  · intro v
    rw [total_append,a.net,b.net,Rat.add_zero]
  intro e m
  exact (List.mem_append.mp m).elim (a.inside _) (b.inside _)

theorem Piece.extra (p : Piece I Z x x κ H) (fixed : A x) (mem : x ∈ anchors) :
    Extra I A anchors Z H := by
  refine ⟨?_,.of_trail I fixed mem p.path,p.inside⟩
  intro v
  rw [p.path.net]
  unfold divergence
  grind

theorem complete (all : ∀ t ∈ rings, Loop I A anchors Z κ t) : Extra I A anchors Z (arcs rings) := by
  induction rings with
  | nil => exact .nil ..
  | cons z rs ih =>
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp all
    exact (u.piece.extra u.fixed u.mem).join (ih v)

def attach (z : Trip V) : Moves V :=
  if z.arcs.isEmpty then [] else ([],[(z.src,z.src)]) :: expand z.src z.src z.arcs

omit [DecidableEq V] in
theorem attach_size (z : Trip V) : (attach z).length ≤ z.arcs.length + 1 := by
  unfold attach
  split
  · exact Nat.zero_le _
  exact Nat.succ_le_succ (expand_size ..)

def Short (I : Instance V) (A : V → Bool) (anchors : List V) (Z : Region V)
    (κ : Rat) (es : Pairs V) :=
  Extra I A anchors Z es ∧ total (metric I) es ≤ κ

theorem attach_spec (u : Loop I A anchors Z κ z₁) (nn : 0 ≤ κ) :
    Through (Both I A κ (Short I A anchors Z κ)) (attach z₁) [] z₁.arcs := by
  by_cases e : z₁.arcs = []
  · rw [e]; exact .stay _
  have first := singleton I u.fixed nn
  have f (es) (p : Piece I Z z₁.src z₁.src κ es) :
      Short I A anchors Z κ es := ⟨p.extra u.fixed u.mem,p.size⟩
  have rest := open_shortcut u.piece u.start u.start e A
  rw [attach,if_neg (by simp [e])]
  refine .trans (.step (.head _) ⟨first,⟨.nil ..,nn⟩,f _ (u.piece.short u.start u.start)⟩) ?_
  exact rest.map id (fun _ _ m d => ⟨.tail _ m,d.1,f _ d.2.1,f _ d.2.2⟩)


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
