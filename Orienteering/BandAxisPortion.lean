import Orienteering.BandAxisBookSize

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

/-- Both alternatives now use lists built from the input alone. The
second retains the entire reward of the interval, including its gaps. -/
theorem cut_or_portion (c : Parameters) (I : Instance V) (a b : V)
    (nn : 0 ≤ β) (gp : 0 < g) (k : 3 ≤ c.K) (kc : c.K ≤ c.C)
    (bd : (c.C:Rat)*g ≤ β) (scale : β ≤ (c.F:Rat)*((c.C:Rat)*g))
    (rn : 0 ≤ ρ) (rp : 0 ≤ R)
    (short : WithinStrip I a R x y zs) (guessed : w ∈ guesses I c.M c.U)
    (wins : Windows c I a x y g (route x y zs) (gaps w.steps) w.steps es n) (sz : n ≤ c.M)
    (sub : es.Sublist (Prune.Path.steps x y zs))
    (sample : Sampling c I x g β w (route x y zs))
    (hit : Contacts I a R β (posts x y w) (route x y zs))
    (ord : Ordered (I.d a) x y (posts x y w) (gaps w.steps) β)
    (first : x = beginAt y w.steps) (pins : mandatory x y w ⊆ w.anchors)
    (cost : total (metric I) (links w.steps) ≤ (c.C:Rat)*g) (subset : posts x y w ⊆ D') :
    let book := build c I a b g β ρ nn
    let L := book.states I a b
    Assigned I a b book i j x (route x y zs) →
    Adjusted I a x β ρ D' (L.past i) (Strip.past I a lo) →
    Adjusted I a y β ρ D' (L.past j) (Strip.past I a hi) →
    Orienteering.Grid.fee I a R y (L.vertex j) = 0 →
    Cuts.Around (space c I a x y g β nn w) x y ρ zs es (allScans c I a g β ρ nn) ∨
      Portion I a b book R (24*ρ+27*((c.C:Rat)*g)) i j (route x y zs)
        (netCredit I x y β ((c.C:Rat)*g) w.steps) 1 := by
  intro book L ad lc rc free
  obtain ⟨start,bi,bj,nest,own⟩ := ad
  revert first
  subst x
  intro first
  have clock : scheduled c I.vertices.length g (initial c I a b g β ρ nn) := ⟨rfl,rfl,rfl⟩
  rcases precomputed c I a b (initial c I a b g β ρ nn) nn gp k kc bd scale clock
      bi bj y rn zs rfl lo hi D' guessed lc rc subset nest own wins sz sub sample hit ord first pins cost
      with cut|col
  · rw [data_eq] at cut
    exact .inl cut
  exact .inr (short_portion col (short.zero rp) free)

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
