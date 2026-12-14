import Orienteering.SeriesLoop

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


def put (H : Pairs V) : List (Trip V) → Moves V
  | [] => []
  | z::rs => lifted (H ++ ·) (attach z) ++ put (H ++ z.arcs) rs

def build (H : Pairs V) (rings : List (Trip V)) : Moves V :=
  (orders rings).flatMap fun ts =>
    put H ts ++ [(H ++ arcs ts,H ++ arcs rings)]

omit [DecidableEq V] in
theorem put_size (H : Pairs V) (ts : List (Trip V)) :
    (put H ts).length ≤ (arcs ts).length + ts.length := by
  induction ts generalizing H with
  | nil => exact Nat.le_refl _
  | cons z ts ih =>
    have := ih (H ++ z.arcs)
    have := attach_size z
    simp only [put,lifted,List.length_append,List.length_map,arcs,List.flatMap_cons,List.length_cons] at *
    omega

omit [DecidableEq V] in
theorem build_size (H : Pairs V) (rings : List (Trip V)) :
    (build H rings).length ≤ 2^rings.length * ((arcs rings).length + rings.length + 1) := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ (orders_size rings))
  apply flat_bound
  intro ts m
  have p := ordered m
  have a := (arcs_perm p).length_eq
  have b := p.length_eq
  have := put_size H ts
  rw [List.length_append,List.length_singleton]
  omega

/-- The ambient paths remain present throughout. -/
def Extension (I : Instance V) (A : V → Bool) (anchors : List V) (Z : Region V)
    (fs : List (Frame V)) (τ : Rat) (H K : Pairs V) :=
  (∃ es, Extra I A anchors Z es ∧ K = H ++ es) ∧ τ ≤ saving I fs anchors K

theorem Extension.more (hist : History I A lam fs s)
    (placed : ∃ es, Extra I A anchors Z es ∧ K = H ++ es)
    (enough : τ ≤ saving I fs anchors K) (p : Short I A anchors Z κ ds) :
    Extension I A anchors Z fs (τ-κ) H (K ++ ds) := by
  obtain ⟨es,w,eq⟩ := placed
  refine ⟨⟨es ++ ds,w.join p.1,by rw [eq,List.append_assoc]⟩,?_⟩
  have := (add_cost hist anchors K ds).1
  have := p.2
  grind

theorem put_spec (hist : History I A lam fs s) (nn : 0 ≤ κ)
    (all : ∀ t ∈ rings, Loop I A anchors Z κ t)
    (good : Safe (saving I fs anchors) τ K rings)
    (placed : ∃ es, Extra I A anchors Z es ∧ K = H ++ es) :
    Through (Both I A κ (Extension I A anchors Z fs (τ-κ) H))
      (put K rings) K (K ++ arcs rings) := by
  induction good with
  | stop =>
    simp only [arcs,List.flatMap_nil,List.append_nil]
    exact .stay _
  | @add K z ts yes _ ih =>
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp all
    have more : ∃ es, Extra I A anchors Z es ∧ K ++ z.arcs = H ++ es := by
      obtain ⟨es,w,eq⟩ := placed
      exact ⟨es ++ z.arcs,w.join (u.piece.extra u.fixed u.mem),by rw [eq,List.append_assoc]⟩
    have tail := ih v more
    have eq : K ++ arcs (z::ts) = (K ++ z.arcs) ++ arcs ts := by simp [arcs]
    rw [eq,put]
    apply Through.append (H' := K ++ z.arcs) _ tail
    have first := attach_spec u nn
    have front : Through (Both I A κ (Extension I A anchors Z fs (τ-κ) H))
        (lifted (K ++ ·) (attach z)) (K ++ []) (K ++ z.arcs) :=
      first.lifted _ (fun _ _ p => ⟨p.1.left K,Extension.more hist placed yes p.2.1,
        Extension.more hist placed yes p.2.2⟩)
    simpa only [List.append_nil] using front

theorem build_spec (hist : History I A lam fs s) (nn : 0 ≤ κ) (fixed : A a)
    (all : ∀ t ∈ rings, Loop I A anchors Z κ t)
    (start : τ ≤ saving I fs anchors H) (finish : τ ≤ saving I fs anchors (H ++ arcs rings)) :
    Through (Both I A κ (Extension I A anchors Z fs (τ-κ) H))
      (build H rings) H (H ++ arcs rings) := by
  obtain ⟨ts,m,safe⟩ := order hist start finish
  have p := ordered m
  have sub : ∀ t ∈ ts, Loop I A anchors Z κ t := fun _ h => all _ (p.subset h)
  have d := put_spec (H := H) hist nn sub safe ⟨[],.nil ..,(List.append_nil _).symm⟩
  have perm := (arcs_perm p).append_left H
  have le : τ-κ ≤ saving I fs anchors (H ++ arcs rings) := by grind
  refine .trans (d.mono (fun _ e => List.mem_flatMap.mpr ⟨_,m,List.mem_append.mpr (.inl e)⟩)) ?_
  exact .step (List.mem_flatMap.mpr ⟨ts,m,List.mem_append.mpr (.inr (.head _))⟩)
    ⟨.same I fixed nn perm,⟨⟨_,complete sub,rfl⟩,by rw [perm_eq hist _ perm];exact le⟩,
      ⟨⟨_,complete all,rfl⟩,le⟩⟩


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
