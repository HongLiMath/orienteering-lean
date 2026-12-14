import Orienteering.LandmarkCap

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


variable {ms : Moves V}

namespace Landmarks
open Discount Discount.Landmark
variable {z₀ : Zone V} {α : Rat}

variable {width budget₀ : Rat} {chosen : Rat → Landmark.Proposal V}

variable {p' : V → Bool} {h₀ : Nat} {ρ : Rat}

variable {task : Task V} {idx : Nat} {points : List V} {a : V} {size₀ : Rat}

open Loops
variable {book : Book V} {i₀ i₁ : Nat} {z' : V} {J₀ : Instance V}
    {restore : V → Option V} {save : Rat} {o : List V}

variable {g : Guess V} {c : Config}
open Loops.Accuracy (extent)

variable {R γ : Rat} {lo hi : List V} {f : V → Bool} {loS hiS : Strip.State V}
    {args : Draft V} {vs : List V} {board : DP.Labels V} {i₂ : Nat}


structure Parameters (c : Config) (R : Rat) : Prop where
  pos : 0 < R
  wide : R ≤ c.width
  huge : 25000000000000000 ≤ (c.idx:Rat)
  many : 100*c.idx ≤ c.n

theorem Parameters.wp (h : Parameters c R) : 0 < c.width :=
  by have := h.pos; have := h.wide; grind

structure LongSegment (I : Instance V) (c : Config) (u v : V) (xs : List V) : Prop where
  central : ∀ z ∈ route u v xs, I.d u z ≤ c.width
  sample : ∃ t, (Landmark.scale c.idx c.n:Rat)*c.width ≤ (c.k:Rat)*t ∧
    Refine.Heavy I c.k t u (xs++[v])

def successive : List V → Pairs V
  | [] | [_] => []
  | x::y::ys => (x,y)::successive (y::ys)

omit [DecidableEq V] in
theorem consecutive_edges (x y : V) (xs : List V) :
    successive (route x y xs) = steps x y xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons z zs ih =>
    change (x,z)::successive (route z y zs) = (x,z)::steps z y zs
    rw [ih]

omit [DecidableEq V] in
theorem preserve_edges (seg : List.IsInfix (route u v xs) (route x y zs)) :
    (steps u v xs).Sublist (steps x y zs) := by
  rw [← consecutive_edges,← consecutive_edges]
  obtain ⟨ps,qs,eq⟩ := seg
  rw [← eq]
  clear eq
  induction ps with
  | nil =>
    rw [List.nil_append]
    induction xs generalizing u with
    | nil =>
      change [(u,v)].Sublist ((u,v) :: successive (v::qs))
      exact .cons₂ _ (List.nil_sublist _)
    | cons z zs ih =>
      exact .cons₂ (u,z) (ih (u := z))
  | cons z ps ih =>
    have aux (a : V) (l : List V) : (successive l).Sublist (successive (a::l)) := by
      cases l with
      | nil => exact .refl _
      | cons b l => exact .cons (a,b) (.refl _)
    exact ih.trans (aux z _)

omit [DecidableEq V] in
theorem stays (seg : List.IsInfix vs (ls ++ rs)) (D : Region V) (z : V)
    (pre : ∀ q ∈ ls, D q ↔ D z) (post : ∀ q ∈ rs, ¬(D q ↔ D z))
    (same : ∀ q ∈ vs, D q ↔ D u) :
    List.IsInfix vs ls ∨ List.IsInfix vs rs := by
  classical
  let p := fun v => decide (D v ↔ D z)
  have one (q) (m : q ∈ ls) : p q = true := decide_eq_true (pre q m)
  have two (q) (m : q ∈ rs) : p q = false := decide_eq_false (post q m)
  by_cases eq : D u ↔ D z
  · left
    have src : vs.filter p = vs := List.filter_eq_self.mpr (fun q m =>
      decide_eq_true ((same q m).trans eq))
    have outside : rs.filter p = [] := List.filter_eq_nil_iff.mpr (fun q m => by simp [two q m])
    have h := seg.filter p
    rw [src,List.filter_append,List.filter_eq_self.mpr one,outside,List.append_nil] at h
    exact h
  right
  let r := fun v => !p v
  have src : vs.filter r = vs := List.filter_eq_self.mpr (fun q m => by
    have h : ¬(D q ↔ D z) := fun bad => eq ((same q m).symm.trans bad)
    simp [r,p,h])
  have outside : ls.filter r = [] := List.filter_eq_nil_iff.mpr (fun q m => by simp [r,one q m])
  have inside : rs.filter r = rs := List.filter_eq_self.mpr (fun q m => by simp [r,two q m])
  have h := seg.filter r
  rw [src,List.filter_append,outside,inside,List.nil_append] at h
  exact h

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
