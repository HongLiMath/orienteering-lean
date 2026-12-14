import Orienteering.LandmarkTransit

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

variable {r : Settings V} (ok : Valid I r x)

open Growth.Completion (onPath)
variable {pins : List V} {us vs : List (Trip V)}

variable {xs ys zs : List V}

open Growth.Completion (unit credit)
open Batch (pin)
variable {s : Growth.State V} {F : List (Frame V)} {ρ : Rat} {out : Result V}

variable {B δ κ τ : Rat} {q : Trip V} {z₀ : V} {a c : List (Trip V)}

variable {w : Rat} {f : Proposal V} {rows : V → List (Prune.Atom V)}
open Prune.Path (steps)

open Growth.Completion.Restricted
variable {anc anc' : List V} {φ : Pairs V → Rat}

variable {G J : Pairs V} {P : Prune.Region V → Prop} {α : Rat}

open Growth.Completion
variable {r' : Settings V} {f' : Proposal V} {js : List Job} {limit : Rat}


theorem menu_shape (h : (ys,f) ∈ Landmark.menu I r u v w n k) :
    f.anchors = [u] ∨ f.anchors = route u v ys := by
  obtain ⟨⟨zs,o,i⟩,_,m⟩ := List.mem_flatMap.mp h
  obtain ⟨p,a,e⟩ := List.mem_map.mp m
  have pair : (zs,p) = (ys,f) := e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
  rcases List.mem_cons.mp a with e | m
  · rw [e,better]
    split
    · exact .inl rfl
    exact .inr rfl
  obtain ⟨ts,_,rfl⟩ := List.mem_map.mp m
  exact .inr rfl

theorem menu_nested (a : (ys,f) ∈ Landmark.menu I r u v w n k)
    (b : (ys,f') ∈ Landmark.menu I r' u v w n k) :
    f'.anchors ⊆ f.anchors ∨ f.anchors ⊆ f'.anchors := by
  have h : [u] ⊆ route u v ys := by
    intro z m
    rw [List.eq_of_mem_singleton m]
    exact .head _
  rcases menu_shape a with e | e <;> rcases menu_shape b with d | d <;> rw [e,d]
  · exact .inl (fun _ m => m)
  · exact .inr h
  · exact .inl h
  exact .inl (fun _ m => m)

theorem short_count (I : Instance V) (r : Settings V) (B : Rat) (f : Proposal V) :
    let ts := short I r B f
    ts.length + (arcs ts).length ≤ 4*units f := by
  have p := first_count I (clear f.anchors (increments (r.frames I))) B
    (arcs f.trips).length f.trips
  unfold short units
  dsimp only
  omega

theorem transit_count (I : Instance V) (r : Settings V) (t D B : Rat) (f f' : Proposal V) :
    (transit I r t D B f f').length ≤ 12*units f + 4*units f' + 6 := by
  let us := pivot I r D B f
  have p := short_count I r B f
  have q := short_count I {r with price := t} B f'
  have size : us.length + (arcs us).length ≤ 4*units f := by
    have h := pivot_count I r D B f
    unfold units us
    omega
  have a := swap_count I (r.frames I) f.anchors (short I r B f) f.anchors us
  have b := swap_count I (r.frames I) f'.anchors (short I {r with price := t} B f') f.anchors us
  simp only [transit,List.length_append]
  unfold us at *
  omega

end Orienteering.Discount.Landmark
