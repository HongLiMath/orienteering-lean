import Orienteering.BandRegionsSplit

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

variable {oldLoops newLoops : List (Trip V)} {leftZone rightZone : Region V}
    {oldCost newCost : Rat}
variable (c : Data I A b l r η limit t κ α m n p₀ js anchors d₀ β L R walks)

open Discount.Reserve
variable {cfg : Scheme V} {ceiling : Rat} {points : List V} {radius rad : Rat}
  {p' : V → Bool} {res : Rat}

variable {cash goal leftCash rightCash leftGoal rightGoal : Rat}

namespace Regions
variable {g : Rat} {B K : Nat} {j : Group V}

def base (d : Layout V) (u : V) := d.groups.any (fun j => j.zone.allowed u)

def around (I : Instance V) (D : Rat) (j : Group V) : Region V :=
  fun v => ∃ x, j.zone.allowed x ∧ I.d x v ≤ D

def areas (I : Instance V) (d : Layout V) (D : Rat) : List (Region V) :=
  (fun _ => False) :: d.groups.map (around I D)

omit [DecidableEq V] in
theorem area_cases (mem : Z ∈ areas I d₀ W) :
    Z = (fun _ => False) ∨ ∃ j ∈ d₀.groups, Z = around I W j := by
  rcases List.mem_cons.mp mem with h|h
  · exact .inl h
  obtain ⟨j,m,rfl⟩ := List.mem_map.mp h
  exact .inr ⟨j,m,rfl⟩

omit [DecidableEq V] in
theorem marked (comp : Batch.applies d₀.groups walks n) :
    Reserve.Marked d₀.groups walks (base d₀) := by
  intro j m e h
  obtain ⟨l,r⟩ := (Bool.and_eq_true _ _).mp ((comp _ m).2 e h)
  exact ⟨List.any_eq_true.mpr ⟨j,m,l⟩,List.any_eq_true.mpr ⟨j,m,r⟩⟩

omit [DecidableEq V] in
theorem near (I : Instance V) (d : Layout V) (radius κ : Rat) :
    Near I (base d) radius κ (areas I d (radius + κ)) := by
  intro x mem
  obtain ⟨j,m,k⟩ := List.any_eq_true.mp mem
  exact ⟨around I (radius + κ) j,List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨_,m,rfl⟩),fun v le => ⟨_,k,le⟩⟩

/-- A fine sample chain keeps possible detours in a single growth block.
Coarse samples alone count towards the number of charged anchors. -/
structure Samples (I : Instance V) (A : V → Bool) (d : Layout V)
    (t rad D : Rat) (anchors : List V) : Prop where
  fixed : ∀ z ∈ anchors, A z
  chains : ∀ j ∈ d.groups, ∃ S : List V, Cuts.Chains I t S ∧
    (∀ v ∈ S, A v) ∧ (∀ v ∈ S, Cuts.Nearby I rad anchors v) ∧
    ∀ v, around I D j v → Cuts.Nearby I t S v

omit [DecidableEq V] in
theorem Samples.common (s : Samples I A d₀ t rad W anchors)
    (mem : Z ∈ areas I d₀ W) (u v : V) (hu : Z u) (hv : Z v) : Cuts.Together I A t u v := by
  rcases area_cases mem with rfl | ⟨j,m,rfl⟩
  · contradiction
  obtain ⟨S,c,f,_,k⟩ := s.chains _ m
  exact c.near f (k _ hu) (k _ hv)

omit [DecidableEq V] in
theorem Samples.close (s : Samples I A d₀ t rad W anchors)
    (m : j ∈ d₀.groups) (hu : around I W j u) : Cuts.Nearby I (rad+t) anchors u := by
  obtain ⟨S,_,_,root,k⟩ := s.chains _ m
  obtain ⟨v,mv,le⟩ := k _ hu
  obtain ⟨z,mz,dist⟩ := root v mv
  have := I.triangle z v u
  exact ⟨_,mz,by grind⟩

theorem Samples.sites (s : Samples I A d₀ t rad W anchors)
    (nn : 0 ≤ W) (cap : g+2*t ≤ W) :
    Sites I (marks A anchors) (base d₀) g t (rad+t) (rad+t) anchors := by
  constructor
  · intro x y h m
    obtain ⟨j,mj,k⟩ := List.any_eq_true.mp h
    exact s.close mj ⟨_,k,Rat.le_trans m cap⟩
  intro x h
  obtain ⟨j,mj,k⟩ := List.any_eq_true.mp h
  obtain ⟨z,mz,dist⟩ := s.close (u := x) mj ⟨x,k,by rw [I.diag]; exact nn⟩
  exact ⟨z,(Bool.and_eq_true _ _).mpr ⟨s.fixed z mz,decide_eq_true mz⟩,dist⟩

end Regions
end Loops
end Series
end Restricted
end Orienteering.Growth.Completion
