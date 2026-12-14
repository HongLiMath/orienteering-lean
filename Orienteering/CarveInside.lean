import Orienteering.CarveInnerMenu

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}

open Loops Growth.Cuts Refine Reserve
variable {t lam b : Rat} {S P : List V} {mask : V → Bool} {u v : V}

open Prune.Path Param Growth.Completion
variable {a₀ : V} {l r₁ η limit δ ε : Rat} {M p₀ : Nat}
  {links : List (V × V)} {gs : List (Group V)} {walks : Group V → List (V × V)}
  {js : List Job} {s₀ : Growth.State V}

namespace Region
variable (f : Region V) (net : Nets f.I f.t b (route x y xs) f.S P)
    {w : Carve.Plan V}

include net in
theorem inside_setup (first : f.start = x)
    (spread : ∃ R, (∀ e ∈ qs, f.J.d e.1 e.2 ≤ R) ∧ Transport.Separated f.J f.origin R qs)
    (bad : ∀ e ∈ qs, Grid.bad f.J f.origin e)
    (room : 4*g < f.gap ∧ g+2*f.t < f.gap ∧ b+f.t+κ < f.gap)
    (ok : Valid f.J g α κ D L n M x y qs (steps x y xs) w) :
    let Z := anchorsOf x y w P
    let A := active Z f.S
    ∃ walks, WindowData f x y xs qs g α κ b n M Z P A
      (w.groups f.J g D L Z) w.links walks := by
  let Z := anchorsOf x y w P
  let A := active Z f.S
  have inc : w.pins ⊆ Z := fun _ m => .tail _ (.tail _ (List.mem_append.mpr (.inl m)))
  have roots : P ⊆ Z := fun _ m => .tail _ (.tail _ (List.mem_append.mpr (.inr m)))
  have fix : ∀ z ∈ Z, A z := fun _ m => decide_eq_true (List.mem_append.mpr (.inl m))
  have pins : ∀ z ∈ f.S, A z := fun _ m => decide_eq_true (List.mem_append.mpr (.inr m))
  have incl : ∀ z, A z → z ∈ route x y xs := by
    obtain ⟨l,r⟩ := Strip.endpoints (Strip.route_ends x y xs)
    intro z h
    have m : z ∈ Z ++ f.S := of_decide_eq_true h
    have sub := ok.pins
    rw [chain_steps] at sub
    simp only [Z,anchorsOf,List.mem_append,List.mem_cons] at m
    rcases m with (eq|eq|m|m)|ms
    · exact eq ▸ l
    · exact eq ▸ r
    · exact sub m
    · exact net.coarse m
    exact net.thin ms
  obtain ⟨paths,sv⟩ := ok.serve Z A inc fix
  refine ⟨paths,first,fix _ (.head _),fix _ (.tail _ (.head _)),incl,fix,pins,roots,net,
    room,sv,sv.demand spread bad⟩

end Region


open Growth.Completion.Restricted.Series.Landmarks
namespace Trial
variable {E q d slots : Nat} {R : Rat} (e : Trial V) (s : Scales slots (variationFactor q) E)

structure Inside (I : Instance V) (a : V) (d : Nat) (R : Rat) (xs : List V) (n : Nat)
    (e : Trial V) (s : Scales slots (variationFactor q) E) (qs : List (V × V)) (δ : Rat) : Prop where
  width : (e.region s I a d R).J.d e.x e.y ≤ (s.maximum:Rat)*s.mesh R
  dist : Transport.span (e.region s I a d R).J qs ≤ (s.maximum:Rat)*s.mesh R
  want : δ ≤ Transport.span (e.region s I a d R).J qs/2 - 33*Scales.tolerance E R
  cheap : total (metric (e.region s I a d R).J) e.w.links ≤ Scales.tolerance E R
  aligned : (e.region s I a d R).J.d a e.y - (e.region s I a d R).J.d a e.x =
    I.d a e.y - I.d a e.x
  valid : ∃ walks, WindowData (e.region s I a d R) e.x e.y xs qs (s.mesh R)
    (Scales.tolerance E R) (s.limit R) (s.spacing₂ R) n s.maximum e.anchors e.P e.fixed
      (e.groups s I a d R) e.w.links walks

variable {e s}

theorem Inside.path (w : Inside I a₀ d R xs n e s qs δ)
    (ep : 256 ≤ E) (deep : 32*s.depth ≤ d) (pos : 0 < R) (pn : 1 ≤ n)
    (diam : ∀ z, (e.region s I a₀ d R).J.d e.x z ≤ (spanUnits q:Rat)*R)
    (time : spacing q d R ≤ Scales.tolerance E R)
    (clock : ((e.anchors.length+cutoff (s.cfg R (e.region s I a₀ d R)) e.P:Nat):Rat)*
        spacing q d R ≤ Scales.tolerance E R) :
    let J := (e.region s I a₀ d R).J
    (e.paths s I a₀ d R n).length ≤
      Precision.lineBound s.maximum s.budget s.diameter E q I.vertices.length ∧
    ∃ ys ∈ e.paths s I a₀ d R n,
      reward J e.x e.y xs ≤ reward J e.x e.y ys ∧
      length J e.x e.y ys ≤ 2*length J e.x e.y xs - (I.d a₀ e.y - I.d a₀ e.x) - δ := by
  have hp : 0 < E := by omega
  let f := e.region s I a₀ d R
  obtain ⟨walks,h⟩ := w.valid
  obtain ⟨earn,edge⟩ := s.radius_budget deep pos
  let N := f.J.vertices.length
  have cover : (spanUnits q:Rat)*R ≤ (Precision.ticks N s.maximum (4*s.budget) E q:Rat)*
      Precision.unit N s.maximum (4*s.budget) (Scales.tolerance E R) := by
    rw [Precision.balance N s.maximum (4*s.budget) q hp R]
    exact Rat.le_refl
  obtain ⟨count,p,mem,re,le⟩ := h.inner_menu (K:=s.diameter)
    cover diam pn (s.mesh_pos pos) rfl edge earn pos ep w.width w.dist w.want (s.exact_mesh R)
    w.cheap (s.diameter_le hp pos) time clock
    (Precision.rates N s.maximum (4*s.budget) (Precision.toll_pos hp pos))
  obtain ⟨ys,eq⟩ := form_whole mem
  refine ⟨by rw [paths,List.length_map]; exact count,ys,List.mem_map.mpr ⟨p,mem,?_⟩,?_,?_⟩
  · rw [eq]; rfl
  · rw [eq] at re
    exact re
  rw [eq] at le
  change length f.J e.x e.y ys + f.J.d a₀ e.x - f.J.d a₀ e.y ≤
    2*(length f.J e.x e.y xs - (f.J.d a₀ e.y - f.J.d a₀ e.x)) - δ at le
  rw [← w.aligned]
  unfold f at le
  grind

end Trial

end Orienteering.Discount.Carve
