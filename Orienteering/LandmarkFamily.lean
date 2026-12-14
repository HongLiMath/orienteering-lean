import Orienteering.LandmarkHeavy
import Orienteering.LandmarkFlowWork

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


namespace Config

/-- For this branch the list depends only on the instance, endpoints and
four scalar parameters. The proof chooses one common guess for all prices. -/
theorem main_case (pw : WithinStrip I a size₀ x y zs)
    (seg : (route u v xs).Sublist (route x y zs))
    (sub : (steps u v xs).Sublist (steps x y zs))
    (nn : 0 ≤ size₀) (wp : 0 < c.width) (wide : size₀ ≤ c.width)
    (central : ∀ z ∈ route u v xs, I.d u z ≤ c.width)
    (huge : 25000000000000000 ≤ (c.idx:Rat)) (many : 100*c.idx ≤ c.n)
    (large : (Landmark.scale c.idx c.n:Rat)*c.width ≤ (c.k:Rat)*t)
    (heavy : Refine.Heavy I c.k t u (xs++[v])) :
    (∃ g ∈ guesses I c.k, g.u = u ∧ g.v = v ∧
      (∀ z ∈ route x y zs, filterAt I x g.u c.width g.points z) ∧
      Splits (g.data c I x) (g.taskOf c x y) zs (c.jobs I x y) (extent I c.width)
        (c.step I.vertices.length) 0 (c.ticks I.vertices.length)) ∨
    ∃ p ∈ c.walks I x y, reward I x y zs ≤ reward I x y p ∧
      length I x y p + 900000000*(500*c.width) ≤ 2*length I x y zs - I.d x y := by
  obtain ⟨ps,mp,marks,mm,keep,h⟩ :=
    heavy_alternative pw seg sub nn wp wide central huge many large heavy 0 1
  let g : Guess V := ⟨u,v,ps,marks⟩
  have mem : g ∈ guesses I c.k := guessed.mpr ⟨mp,mm⟩
  obtain ⟨sizes,alt⟩ := h (terminals x y) (by simp [terminals]) (by simp [terminals])
    (terminals_on x y zs)
  have mesh := mesh_for wp mem x y
  rcases alt _ _ _ 0 _ mesh Rat.le_refl with cut | paid
  · exact .inl ⟨g,mem,rfl,rfl,keep,cut⟩
  have tn : 0 ≤ 500*c.width := by grind
  have fine₀ : (precisionFactor I.vertices.length
      (allBound c.n c.k I.vertices.length):Rat)*c.step I.vertices.length ≤ 500*c.width := by
    have := fine wp I.vertices.length
    grind
  have saved := room _ _ (step_nn wp _) tn (ρ := 0) (by grind) fine₀
  obtain ⟨p,present,credit,len⟩ := Funded.restored (g := g) (c := c) (I := I) (x := x) (y := y)
    paid keep mesh sizes saved
  exact .inr ⟨p,List.mem_flatMap.mpr ⟨g,mem,present⟩,credit,len⟩

theorem near_case (pw : WithinStrip I a size₀ x y zs)
    (seg : (route u v xs).Sublist (route x y zs))
    (sub : (steps u v xs).Sublist (steps x y zs))
    (nn : 0 ≤ size₀) (wp : 0 < c.width) (wide : size₀ ≤ c.width)
    (central : ∀ z ∈ route u v xs, I.d u z ≤ c.width)
    (huge : 25000000000000000 ≤ (c.idx:Rat)) (many : 100*c.idx ≤ c.n)
    (large : (Landmark.scale c.idx c.n:Rat)*c.width ≤ (c.k:Rat)*t)
    (heavy : Refine.Heavy I c.k t u (xs++[v]))
    (left : I.d u x ≤ 250*c.width) (right : I.d u y ≤ 250*c.width) :
    ∃ p ∈ c.walks I x y, reward I x y zs ≤ reward I x y p ∧
      length I x y p + 900000000*(500*c.width) ≤ 2*length I x y zs - I.d x y := by
  rcases main_case pw seg sub nn wp wide central huge many large heavy with
    ⟨g,_,eq,_,keep,cut⟩ | found
  · have mid := keep g.u (by rw [eq]; exact seg.subset (.head _))
    exfalso
    refine no_split_in_ball ?_ ?_ cut
    · change (screen I x g.u c.width g.points).d g.u x ≤ 250*c.width
      rw [screen_metric mid (keep x (.head _)),eq]
      exact left
    change (screen I x g.u c.width g.points).d g.u y ≤ 250*c.width
    rw [screen_metric mid (keep y (by simp [route])),eq]
    exact right
  exact found

end Config

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
