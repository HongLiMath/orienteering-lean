import Orienteering.SeriesPlain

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

open Addition
variable {lines : List (DP.Arc V)} {p' : V → Bool} {res : Rat}


def bothEnds (I : Instance V) (A : V → Bool) (b : Plan V) (l r : Rat) (H H' : Pairs V)
    (lines : List (DP.Arc V)) :=
  ordinaryList I A (reroute b H) l ++ ordinaryList I A (reroute b H') r ++ lines

def makeSlot (I : Instance V) (A : V → Bool) (b : Plan V) (l r : Rat)
    (H H' : Pairs V) (p p' : V → Bool) (zs : List V) (res : Rat) (lines : List (DP.Arc V)) :
    DP.Slot V :=
  ⟨reward I b.x b.y zs,baseline I b zs + res,outputAt I A (reroute b H) l p,
    outputAt I A (reroute b H') r p',bothEnds I A b l r H H' lines⟩

theorem both_size (I : Instance V) (A : V → Bool) (b : Plan V) (lo : 0 ≤ l) (hi : 0 ≤ r)
    (H H' : Pairs V) (lines : List (DP.Arc V))
    (safe : ∀ e ∈ lines, e.credit ≤ value I (e.emit ++ [b.y])) :
    (bothEnds I A b l r H H' lines).length ≤ 2*blockBound I.vertices.length + lines.length ∧
    ∀ e ∈ bothEnds I A b l r H H' lines, e.credit ≤ value I (e.emit ++ [b.y]) := by
  have a := ordinary_size I A (reroute b H) lo
  have d := ordinary_size I A (reroute b H') hi
  constructor
  · simp only [bothEnds,List.length_append]
    omega
  intro e me
  rcases List.mem_append.mp me with u | u
  · exact (List.mem_append.mp u).elim (a.2 e) (d.2 e)
  exact safe e u

theorem assemble {fl fr : Rat} (pos : 0 ≤ l) (u : PricedEnd I A b l l zs p H fl)
    (v : PricedEnd I A b r l zs p' H' fr)
    (go : ∀ slot : DP.Slot V, slot.target = reward I b.x b.y zs → slot.base = baseline I b zs →
      lines ⊆ slot.menu → Bridge slot (4*l) τ (atPlan I A b l p H) (atPlan I A b r p' H'))
    (left : fl ≤ res) (right : fr ≤ res) (pay : τ ≤ res + δ) :
    DP.Menu (4*l) δ (makeSlot I A b l r H H' p p' zs res lines) := by
  let a := makeSlot I A b l r H H' p p' zs res lines
  let slot := {a with base := baseline I b zs}
  have h := go slot rfl rfl (fun _ m => List.mem_append.mpr (.inr m))
  have br : Bridge a (4*l) δ (atPlan I A b l p H) (atPlan I A b r p' H') :=
    raise_price h (fun _ e => e) rfl (by simp only [slot,a,makeSlot]; grind)
  change DP.Menu (4*l) δ a
  refine ⟨List.mem_append.mpr (.inl (List.mem_append.mpr (.inl u.mem))),
    List.mem_append.mpr (.inl (List.mem_append.mpr (.inr v.mem))),?_,?_,by grind,?_⟩
  · have := u.cost
    simp only [a,makeSlot]
    grind
  · have := v.cost
    simp only [a,makeSlot]
    grind
  rw [← u.credit,← v.credit] at br
  exact br


end Series

end Restricted

end Orienteering.Growth.Completion
