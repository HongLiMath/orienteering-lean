import Orienteering.BandRegionsRetain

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
variable {g : Rat} {base : V → Bool} {r₀ : Ring V} {rs₀ ls₀ : List (Ring V)}
  {areas : List (Region V)} {sites : List V}

def Near (I : Instance V) (base : V → Bool) (radius κ : Rat) (areas : List (Region V)) :=
  ∀ x, base x → ∃ Z ∈ areas, ∀ y, I.d x y ≤ radius+κ → Z y

theorem local_rings (fixed : A a) (pos : 0 ≤ lam) (tp : 0 ≤ t) (gp : 0 < g)
    (u : Sites I (marks A anchors) base g t radius rad points)
    (merged : ∀ j ∈ jobs, ∀ e ∈ walks j,
      (sample I A lam t).rep e.1 = (sample I A lam t).rep e.2)
    (marked : Reserve.Marked jobs walks base)
    (many : Batch.Many I (run I A lam).periods jobs walks anchors (2*g)
      (points.length*points.length + 2*(areas.length*n + 1)))
    (zone : Near I base radius κ areas) :
    ∃ Z ∈ areas, ∃ rs : List (Ring V), rs.length = n ∧
      ValidRings I A lam t g radius (2*rad) base rs ∧
      (∀ r ∈ rs, r.root ∈ anchors ∧ ∀ y, I.d r.left.trip.src y ≤ radius + κ → Z y) ∧
      avoidMarks anchors (run I A lam).periods rs := by
  obtain ⟨rs,_,size,valid,roots,avoid⟩ := many_roots fixed pos tp gp u merged marked many
  let P := fun (r : Ring V) (Z : Region V) => ∀ y, I.d r.left.trip.src y ≤ radius + κ → Z y
  have near : ∀ r ∈ rs, ∃ Z ∈ areas, P r Z :=
    fun _ m => zone _ (valid.valid _ m).left.2.1.start
  obtain ⟨Z,m,ys,sub,sz,inside⟩ := pick P areas rs near (show areas.length*n < rs.length by omega)
  have ok := retain pos valid avoid sub sz
  exact ⟨Z,m,ys,sz,ok.2.1,fun r mr => ⟨roots r (sub.subset mr),inside r mr⟩,ok.2.2⟩

theorem supply (fixed : A a) (pos : 0 ≤ lam) (tp : 0 ≤ t)
    (v : ValidRings I A lam t g radius (2*rad) base rs₀)
    (loc : ∀ r ∈ rs₀, r.root ∈ anchors ∧ ∀ y, I.d r.left.trip.src y ≤ radius + κ → Z y)
    (off : avoidMarks anchors (run I A lam).periods rs₀)
    (size : n ≤ rs₀.length)
    (nn : 0 ≤ κ) (len : 2*g+4*t+2*radius+4*rad ≤ κ)
    (enough : 2*τ + 2*δ ≤ (n : Rat)*(2*g - 2*radius - 4*rad)) :
    ∃ ts ∈ catalogAt I A lam g base n, ts.length = n ∧
      Supply I A (run I A lam).periods anchors Z a κ τ δ ts := by
  have sz : (rs₀.take n).length = n := by rw [List.length_take,Nat.min_eq_left size]
  have sub := List.take_sublist n rs₀
  obtain ⟨m,valid,avoid⟩ := retain pos v off sub sz
  refine ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,by rw [List.length_map,sz],fixed,nn,?_,?_⟩
  · intro z mz
    obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mz
    obtain ⟨root,near⟩ := loc r (sub.subset mr)
    exact ring_loop (valid.valid r mr) root len near
  have low := rings_paid pos tp valid avoid
  rw [sz] at low
  exact Rat.le_trans enough low

end Regions
end Loops
end Series
end Restricted
end Orienteering.Growth.Completion
