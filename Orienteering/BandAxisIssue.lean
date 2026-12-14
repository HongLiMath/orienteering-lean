import Orienteering.BandAxisMerged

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

/-- All queries and all their price points are fixed before the
comparison route is quantified. In the cut case the cut is constant
on every comparison step of every window. -/
theorem issue (c : Parameters) (I : Instance V) (a b : V) (base : Book V)
    (nn : 0 ≤ β) (gp : 0 < g) (k : 3 ≤ c.K) (kc : c.K ≤ c.C)
    (bd : (c.C:Rat)*g ≤ β) (scale : β ≤ (c.F:Rat)*((c.C:Rat)*g))
    (clock : scheduled c I.vertices.length g base)
    (bi : i ≤ base.ports.length+1) (bj : j ≤ base.ports.length+1)
    (y : V) (rn : 0 ≤ ρ) (zs : List V)
    (guessed : w ∈ guesses I c.M c.U) :
    let book := includeAll c I a b base g β nn
    let L := book.states I a b
    let x := L.vertex i
    let vs := route x y zs
    let J := data c I L i j a y g β nn w
    let s := settings c I L i a y g β w
    L.past i ⊆ L.past j → (∀ v ∈ vs, v ∉ L.past i ∧ v ∈ L.past j) →
    Windows c I a x y g vs (gaps w.steps) w.steps es n → n ≤ c.M →
    es.Sublist (Prune.Path.steps x y zs) →
    Sampling c I x g β w vs → Contacts I a R β (posts x y w) vs →
    Ordered (I.d a) x y (posts x y w) (gaps w.steps) β →
    x = beginAt y w.steps → mandatory x y w ⊆ w.anchors →
    total (metric I) (links w.steps) ≤ (c.C:Rat)*g →
    Cuts.Around J x y ρ zs es (flags s J book.tasks s.limit (mesh s J) s.m) ∨
      Component I a b book (24*ρ+27*s.α) i j (reward I x y zs)
        (referenceAt I a y L i j zs) 0 (saving I β s.α w) := by
  intro book L x vs J s nest own windows sz sub sample hit ord first pins cost
  have bound := (guess_mem I).mp guessed
  have mem := in_book c I a b base g nn bi bj y bound
  have merged := windows.merged nn gp k kc bd L i j hit sample
  obtain ⟨tp,kp,_⟩ := room gp k kc bd
  have prep := Windows.prepare (s := s) windows rfl rfl nn gp k kc bd L i j
    sample hit ord first pins cost rfl
  obtain ⟨count,price,walks,pl,part⟩ := prep
  have last := fixedAnchor (w := w) (v := y) (pins (.tail _ (.head _)))
  exact install_item (book := book) (a := a) (b := b) (i := i) (j := j)
    (w := w) (es := es) (qs := es) (zs := zs) (walks := walks)
    c nn gp k kc scale clock bound bj mem nest own hit (sample.keeps tp kp)
    windows.contents.2.1 pl price (Nat.le_trans count sz) part sample.on_route sub
    last rn merged merged

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
