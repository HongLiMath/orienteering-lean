import Orienteering.SeriesOrder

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


theorem singleton (I : Instance V) (fixed : A x) (nn : 0 ≤ κ) :
    Edit I A κ [] [(x,x)] := by
  constructor
  · intro es ds
    simp only [List.append_nil,List.append_assoc,List.cons_append,List.nil_append]
    refine ⟨x,x,.inl fixed,?_,?_⟩
    · simp only [Wood.add,if_true]
      apply same_of_cover
      · intro e me
        rcases List.mem_append.mp me with m | m
        · exact Virtual.covers I (List.mem_append.mpr (.inl m))
        rcases List.mem_cons.mp m with rfl | m
        · rfl
        exact Virtual.covers I (List.mem_append.mpr (.inr m))
      intro e me
      apply Virtual.covers
      simp at me ⊢
      grind
    intro v
    simp [onPath,or_and_right,exists_or]
    grind
  simp only [total,metric,I.diag]
  grind

omit [DecidableEq V] in
theorem shortcut (I : Instance V) (p : Trail x y es) : I.d x y ≤ total (metric I) es := by
  induction p with
  | nil x => rw [I.diag,total]; exact Rat.le_refl
  | @cons v x y es d ih =>
    rw [total]
    exact Rat.le_trans (I.triangle x v y) (Rat.add_le_add_left.mpr ih)

/-- Open a shortcut one vertex at a time. The final edge is already
a shortcut and requires no edit. -/
def expand (x y : V) : Pairs V → Moves V
  | [] => []
  | [_] => []
  | e::f::es =>
    ([(x,y)],[e,(e.2,y)]) :: lifted (e :: ·) (expand e.2 y (f::es))

omit [DecidableEq V] in
theorem expand_size (x y : V) (es : Pairs V) : (expand x y es).length ≤ es.length := by
  induction es generalizing x with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    cases es with
    | nil => exact Nat.zero_le _
    | cons f es =>
      rw [expand,lifted,List.length_cons,List.length_map,List.length_cons]
      exact Nat.succ_le_succ (ih _)

structure Piece (I : Instance V) (Z : Region V) (x y : V) (κ : Rat) (H : Pairs V) : Prop where
  path : Trail x y H
  inside : ∀ e ∈ H, Z e.1 ∧ Z e.2
  size : total (metric I) H ≤ κ

omit [DecidableEq V] in
theorem Piece.short (d : Piece I Z x y κ H) (a : Z x) (b : Z y) :
    Piece I Z x y κ [(x,y)] :=
  ⟨.cons (.nil _),fun e m => by
    have eq := List.eq_of_mem_singleton m
    subst e
    exact ⟨a,b⟩,by simpa only [total,Rat.add_zero,metric] using Rat.le_trans (shortcut I d.path) d.size⟩

omit [DecidableEq V] in
theorem Piece.push (d : Piece I Z z y (κ-I.d x z) H) (a : Z x) (c : Z z) :
    Piece I Z x y κ ((x,z)::H) := by
  refine ⟨.cons d.path,?_,?_⟩
  · intro e m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨a,c⟩
    exact d.inside e m
  rw [total]
  simp only [metric]
  have := d.size
  grind

theorem open_shortcut (p : Piece I Z x y κ es) (a : Z x) (b : Z y)
    (ne : es ≠ []) (A : V → Bool) :
    Through (Both I A κ (Piece I Z x y κ)) (expand x y es) [(x,y)] es := by
  have path := p.path
  induction path generalizing κ with
  | nil => exact (ne rfl).elim
  | @cons v x y es d ih =>
    have c : Z v := (p.inside _ (.head _)).2
    have rest : Piece I Z v y (κ-I.d x v) es := by
      refine ⟨d,fun _ m => p.inside _ (.tail _ m),?_⟩
      have len := p.size
      rw [total] at len
      simp only [metric] at len
      grind
    cases es with
    | nil => cases d; exact .stay _
    | cons e es =>
      have first := p.short a b
      have next := (rest.short c b).push a c
      have split : Edit I A κ [(x,y)] [(x,v),(v,y)] := by
        refine ⟨(Edit.split I A y (x := x) (y := v) Rat.le_refl).1,?_⟩
        have le := next.size
        have z := I.nonneg x y
        simp only [total,metric] at le ⊢
        grind
      have tail := ih rest c b (by simp)
      rw [expand]
      refine .trans (.step (.head _) ⟨split,first,next⟩) ?_
      apply Through.mono (ns := _)
        (ms := lifted ((x,v) :: ·) (expand v y (e::es))) _ (fun _ m => .tail _ m)
      apply Through.lifted tail
      intro u w h
      have m := h.1.left [(x,v)]
      have sum : total (metric I) ((x,v)::w) ≤ total (metric I) ((x,v)::u) + κ := by
        have le := m.2
        rw [List.singleton_append,List.singleton_append] at le
        have z := I.nonneg x v
        grind
      exact ⟨⟨m.1,sum⟩,h.2.1.push a c,h.2.2.push a c⟩


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
