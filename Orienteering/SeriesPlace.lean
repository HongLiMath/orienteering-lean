import Orienteering.SeriesLayout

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


variable {axis : Option (V → Rat)}

theorem Demand.rooted (d : Demand I A anchors a x y jobs links devs axis) :
    Rooted I A anchors links := by
  rintro K sub v ⟨e,m,w⟩
  obtain ⟨pin,mv⟩ := d.marked e m
  refine ⟨_,mv,pin,?_⟩
  rcases w with rfl | rfl
  · rfl
  exact (Virtual.covers I (sub m)).symm

theorem Demand.net (d : Demand I A anchors a x y jobs links devs axis)
    (p : Panel I A anchors fs amount jobs α H) (v : V) :
    total (divergence v) (H ++ links) = total (divergence v) (requests x y devs) := by
  rw [← d.req,total_append,total_append,p.net]

theorem Placed.stop (I : Instance V) (A : V → Bool) (anchors : List V) (a : V)
    (fs : List (Frame V)) (amount : Group V → Rat) (x : V) (offset : Rat) :
    Placed I A anchors a fs amount 0 (.stop x offset) [] :=
  ⟨fun _ => .nil _,by simp [Rooted,onPath],by simp only [Layout.width,Layout.gain,total]; grind,
    ⟨[],Panel.nil ..,.nil⟩⟩

theorem Placed.gap (p : Placed I A anchors a fs amount α d₀ H)
    (eq : g₀.r = d₀.start) : Placed I A anchors a fs amount α (.gap g₀ d₀) H := by
  refine ⟨fun h => Gap.Pattern.gap g₀ ?_,p.paths,p.long,p.panel⟩
  rw [eq]; exact p.layout h

theorem Placed.win (p : Placed I A anchors a fs amount D₁ d₀ H')
    (d : Demand I A anchors a x d₀.start jobs links devs axis)
    (u : Panel I A anchors fs amount jobs D₀ H) (le : D₀ + D₁ ≤ α) :
    Placed I A anchors a fs amount α (.win x jobs links devs axis d₀) ((H ++ links) ++ H') := by
  have parity := Euler.transfer (Euler.base x d₀.start devs) (d.net u)
  have whole := (u.paths.join d.rooted).join p.paths
  refine ⟨fun f => .window parity (p.layout f),whole,?_,?_⟩
  · obtain ⟨R,sz,spread⟩ := d.spread
    have long := Window.force_axis I d.lip (d.net u) sz spread d.dev
    have := p.long
    rw [Layout.width,Layout.gain,total_append]
    grind
  obtain ⟨K,k,eq⟩ := p.panel
  refine ⟨_,u.join k le,(eq.append_left (H ++ links)).trans ?_⟩
  simp only [Layout.transitions,List.append_assoc]
  simpa only [List.append_assoc] using
    ((List.perm_append_comm (l₁ := links) (l₂ := K)).append_right d₀.transitions).append_left H

theorem Fits.endpoints (p : Fits I A anchors a d₀)
    (h : History I A lam fs s) (tr : ∀ j ∈ d₀.groups, End I A anchors fs amount j (sol j)) :
    Placed I A anchors a fs amount 0 d₀ (d₀.edges sol) := by
  induction p with
  | stop => exact .stop ..
  | gap eq _ ih => exact (ih tr).gap eq
  | win d _ ih =>
    have k := List.forall_mem_append.mp tr
    exact (ih k.2).win d (end_panel k.1 h) (by grind)


end Series

end Restricted

end Orienteering.Growth.Completion
