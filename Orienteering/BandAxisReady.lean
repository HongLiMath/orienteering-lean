import Orienteering.BandAxisFront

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

theorem precomputed (c : Parameters) (I : Instance V) (a b : V) (base : Book V)
    (nn : 0 ≤ β) (gp : 0 < g) (k : 3 ≤ c.K) (kc : c.K ≤ c.C)
    (bd : (c.C:Rat)*g ≤ β) (scale : β ≤ (c.F:Rat)*((c.C:Rat)*g))
    (clock : scheduled c I.vertices.length g base)
    (bi : i ≤ base.ports.length+1) (bj : j ≤ base.ports.length+1)
    (y : V) (rn : 0 ≤ ρ) (zs : List V)
    (empty : base.queries = []) (lo hi : Strip.State V) (D' : List V) (guessed : w ∈ guesses I c.M c.U) :
    let book := includeAll c I a b base g β nn
    let L := book.states I a b
    let x := L.vertex i
    let vs := route x y zs
    let J := data c I L i j a y g β nn w
    let s := settings c I L i a y g β w
    Adjusted I a x β ρ D' (L.past i) (Strip.past I a lo) →
    Adjusted I a y β ρ D' (L.past j) (Strip.past I a hi) →
    posts x y w ⊆ D' →
    L.past i ⊆ L.past j → (∀ v ∈ vs, v ∉ L.past i ∧ v ∈ L.past j) →
    Windows c I a x y g vs (gaps w.steps) w.steps es n → n ≤ c.M →
    es.Sublist (Prune.Path.steps x y zs) →
    Sampling c I x g β w vs → Contacts I a R β (posts x y w) vs →
    Ordered (I.d a) x y (posts x y w) (gaps w.steps) β →
    x = beginAt y w.steps → mandatory x y w ⊆ w.anchors →
    total (metric I) (links w.steps) ≤ (c.C:Rat)*g →
    Cuts.Around J x y ρ zs es (allScans c I a g β ρ nn) ∨
      Component I a b book (24*ρ+27*s.α) i j (reward I x y zs)
        (referenceAt I a y L i j zs) 0 (netCredit I x y β s.α w.steps) := by
  intro book L x vs J s lc rc subset nest own wins sz sub sample hit ord first pins cost
  obtain ⟨tp,kp,_⟩ := room gp k kc bd
  have agree := outside_ends nn rn hit (sample.keeps tp kp) subset lc rc
  rcases issue_core c I a b base nn gp k kc bd scale clock bi bj y rn zs empty
      (betweenStates I a lo hi) guessed agree nest own wins sz sub sample hit ord first pins cost
      with ⟨φ,m,cross⟩|column
  · exact .inl ⟨φ,scanned c I a x y g ρ nn lo hi guessed m,cross⟩
  exact .inr column

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
