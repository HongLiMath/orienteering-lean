import Orienteering.CarveInterval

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


def anchorsOf (x y : V) (w : Carve.Plan V) (P : List V) := x::y::(w.pins++P)
def active (Z S : List V) := mark (Z++S)

def wideGap (g t b κ : Rat) := 5*g + 3*t + b + κ

omit [DecidableEq V] in
theorem room_gap (gp : 0 < g) (tp : 0 ≤ t) (bp : 0 ≤ b) (kp : 0 ≤ κ) :
    0 ≤ wideGap g t b κ ∧ 4*g < wideGap g t b κ ∧ g+2*t < wideGap g t b κ ∧
      b+t+κ < wideGap g t b κ := by unfold wideGap; grind

namespace Region
variable (f : Region V) (net : Nets f.I f.t b (route x y xs) f.S P)
    {w : Carve.Plan V}

include net in
theorem bad (bad : Grid.bad f.I f.origin (x,y)) : Grid.bad f.J f.origin (x,y) := by
  obtain ⟨l,r⟩ := Strip.endpoints (Strip.route_ends x y xs)
  unfold Grid.bad at *
  dsimp only at bad ⊢
  rw [f.shifted (f.covers net r),f.shifted (f.covers net l),f.agrees net x l y r]
  grind

include net in
theorem setup (first : f.start = x) (bad : Grid.bad f.I f.origin (x,y))
    (room : 4*g < f.gap ∧ g+2*f.t < f.gap ∧ b+f.t+κ < f.gap)
    (ok : Valid f.J g α κ D L n M x y [(x,y)] (steps x y xs) w) :
    let Z := anchorsOf x y w P
    let A := active Z f.S
    ∃ walks, WindowData f x y xs [(x,y)] g α κ b n M Z P A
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
    room,sv,sv.demand ?_ ?_⟩
  · refine ⟨f.J.d x y,?_,by simp [Transport.Separated]⟩
    intro e m
    obtain rfl := List.mem_singleton.mp m
    exact Rat.le_refl
  intro e m
  obtain rfl := List.mem_singleton.mp m
  exact f.bad net bad

end Region

end Orienteering.Discount.Carve
