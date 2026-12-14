import Orienteering.BandAxisSplit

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

/-- The interval either provides two smaller intervals in the same
network, without separating any protected edge, or supplies a reward
column for the entire interval. The column is used at the multiplier
selected for the whole route. -/
theorem split_or_portion (c : Parameters) (I : Instance V) (a b : V)
    (nn : 0 ≤ β) (gp : 0 < g) (k : 3 ≤ c.K) (kc : c.K ≤ c.C)
    (bd : (c.C:Rat)*g ≤ β) (scale : β ≤ (c.F:Rat)*((c.C:Rat)*g))
    (rn : 8*γ ≤ ρ) (pos : 0 ≤ γ) (small : γ ≤ R)
    (lim : Exterior I a γ (route x y zs) es)
    (short : WithinStrip I a R x y zs) (guessed : w ∈ guesses I c.M c.U)
    (wins : Windows c I a x y g (route x y zs) (gaps w.steps) w.steps es n) (sz : n ≤ c.M)
    (sub : es.Sublist (Prune.Path.steps x y zs))
    (sample : Sampling c I x g β w (route x y zs))
    (hit : Contacts I a R β (posts x y w) (route x y zs))
    (ord : Ordered (I.d a) x y (posts x y w) (gaps w.steps) β)
    (first : x = beginAt y w.steps) (pins : mandatory x y w ⊆ w.anchors)
    (cost : total (metric I) (links w.steps) ≤ (c.C:Rat)*g) :
    let book := build c I a b g β ρ nn
    let D := posts x y w
    PlacedAt I a b book β ρ D i j lo hi x y (route x y zs) →
    Orienteering.Grid.fee I a R y (book.node I a b j) = 0 →
    Divides I a b book β ρ D i j lo hi x y (route x y zs) es ∨
      Portion I a b book R (24*ρ+27*((c.C:Rat)*g)) i j (route x y zs)
        (netCredit I x y β ((c.C:Rat)*g) w.steps) 1 := by
  intro book D ad free
  rcases cut_or_portion c I a b nn gp k kc bd scale (by grind) (by grind)
      short guessed wins sz sub sample hit ord first pins cost (List.Subset.refl _)
      ad.assigned ad.low ad.high free with cut|p
  · obtain ⟨tp,kp,_⟩ := room gp k kc bd
    exact .inl (split_at_state nn rn pos small hit (sample.keeps tp kp) lim
      (posts_bound x y ((guess_mem _).mp guessed)) cut ad)
  exact .inr p

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
