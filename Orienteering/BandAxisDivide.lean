import Orienteering.BandAxisChildren

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {s : Settings V} {w : Guess V} {p : V → Rat} {R : Rat} {J : Instance V}

variable {i j : Nat} {ports : List (Port V)} {b : V} {L : DP.Labels V}

variable {c : Parameters} {book : Book V} {save : Rat}

variable {f A : V → Bool} {S : List V} {u : V} {j₀ : Group V}

variable {e : V × V} {q : V → Rat}

variable {P Q : V → Bool} {base : Book V} {ps : List (Part V)}

open Carve.Band.Boundary.Whole.Sweep.Metered Poly

variable {lo hi : Strip.State V} {l r : List V} {φ : V → Bool} {γ : Rat}

variable {D' : List V} {lefts rights : List V} {o : V}

/-- Only vertices incident to an edge available for a cut need a
small deviation bound. Protected windows can contain large reversals. -/
def AtBoundary (I : Instance V) (a : V) (γ : Rat) (vs : List V) (u : V) :=
  (∀ z, z = u ∨ (z,u) ∈ Grid.pairs vs → InOrderAt I a z u γ) ∧
  (∀ z, u = z ∨ (u,z) ∈ Grid.pairs vs → InOrderAt I a u z γ)

def Exterior (I : Instance V) (a : V) (γ : Rat) (vs : List V) (ds : Pairs V) :=
  ∀ u v, List.IsInfix [u,v] vs → (u,v) ∉ ds →
    AtBoundary I a γ vs u ∧ AtBoundary I a γ vs v

omit [DecidableEq V] in
theorem exterior_of_limited (nn : 0 ≤ γ) (lim : Strip.Limited I a γ vs) (ds : Pairs V) :
    Exterior I a γ vs ds := by
  have h (u : V) : AtBoundary I a γ vs u :=
    ⟨fun _ z => ordered_pair nn lim z,fun _ z => ordered_pair nn lim z⟩
  exact fun u v _ _ => ⟨h u,h v⟩

structure PlacedAt (I : Instance V) (a b : V) (book : Book V)
    (β ρ : Rat) (D : List V) (i j : Nat) (lo hi : Strip.State V)
    (x y : V) (vs : List V) : Prop where
  assigned : Assigned I a b book i j x vs
  low : Adjusted I a x β ρ D ((book.states I a b).past i) (Strip.past I a lo)
  high : Adjusted I a y β ρ D ((book.states I a b).past j) (Strip.past I a hi)
  bounds : Bounds I a x y ρ ((book.states I a b).past i) ((book.states I a b).past j)

theorem children (nn : 0 ≤ β) (rn : 8*γ ≤ ρ) (pos : 0 ≤ γ) (scale : γ ≤ R)
    (hit : Contacts I a R β (posts x y w) ((l++[u])++v::r))
    (keep : ∀ z ∈ (l++[u])++v::r, trim c I x g β w z)
    (lim : AtBoundary I a γ ((l++[u])++v::r) u ∧ AtBoundary I a γ ((l++[u])++v::r) v)
    (size : (posts x y w).length ≤ 2*c.M)
    (clear : Cuts.ClearEnds (space c I a x y g β nn w) x y ρ (fun z => φ z = true))
    (mx : x ∈ l++[u]) (my : y ∈ v::r)
    (left : ∀ z ∈ l++[u], φ z = φ x)
    (right : ∀ z ∈ v::r, φ z ≠ φ x)
    (mem : φ ∈ allScans c I a g β ρ nn) :
    let book := build c I a b g β ρ nn
    let D := posts x y w
    PlacedAt I a b book β ρ D i j lo hi x y ((l++[u])++v::r) →
    ∃ n, PlacedAt I a b book β ρ D i n lo (.before u v) x u (l++[u]) ∧
      PlacedAt I a b book β ρ D n j (.after u v) hi v y (v::r) := by
  intro book D ad
  obtain ⟨step,before,after⟩ := along_cut u v l r
  have bound := lim.1.2 v (.inr step)
  have atU := left u (List.mem_append.mpr (.inr (.head _)))
  obtain ⟨l₀,r₀⟩ := partition_front (φ := φ) hit scale rn step before after
    (fun _ m _ => ⟨lim.1.1 _ (before _ m),bound⟩)
    (fun _ m _ => ⟨bound,lim.2.2 _ (after _ m)⟩) (fun z m => (left z m).trans atU.symm)
    (fun z m => by rw [atU]; exact right z m)
  have mu : u ∈ l++[u] := List.mem_append.mpr (.inr (.head _))
  have mv : v ∈ v::r := .head _
  have closeL := lim.2.1 x (.inr
    ((Strip.pairs_join ..).mpr (.inr (.inr ⟨mx,mv⟩))))
  have closeR := lim.1.2 y (.inr
    ((Strip.pairs_join ..).mpr (.inr (.inr ⟨mu,my⟩))))
  have neq : φ u ≠ φ y := by rw [left u mu]; exact Ne.symm (right y my)
  obtain ⟨lc,rc,ordL,ordR⟩ := clear_nested nn rn pos hit keep clear
    (List.mem_append.mpr (.inl mx)) (List.mem_append.mpr (.inr my))
    (List.mem_append.mpr (.inl mu)) (List.mem_append.mpr (.inr mv))
    (right v mv) neq closeL closeR (lim.1.1 _ (before _ mx)).1
    (lim.2.2 _ (after _ my)).1 bound.1 ad.bounds D
  obtain ⟨n,bn,bv,bp⟩ := boundary_port b u v mem size
  obtain ⟨l₁,r₁⟩ := divided ad.assigned bn bv bp lc rc l₀ r₀
  obtain ⟨al,ar⟩ := front_close I a u v β ρ D φ
  change (book.states I a b).past n = adjustedFront I a u v β ρ D φ at bp
  rw [← bp] at al ar ordL ordR
  exact ⟨n,⟨l₁,ad.low,al,ordL⟩,⟨r₁,ar,ad.high,ordR⟩⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
