import Orienteering.BandAxisSaving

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

def ceiling (c : Parameters) (N : Nat) (g : Rat) :=
  ((factor c.M c.F*(N+1):Nat):Rat)*((c.C:Rat)*g)

def spacingAt (c : Parameters) (N : Nat) (g : Rat) :=
  Carve.Precision.unit N c.M (4*budget c.M c.K c.C) ((c.C:Rat)*g)

def countAt (c : Parameters) (N : Nat) :=
  ticks c.M c.K c.C (factor c.M c.F) N

def scheduled (c : Parameters) (N : Nat) (g : Rat) (book : Book V) :=
  book.limit = ceiling c N g ∧ book.mesh = spacingAt c N g ∧ book.times = countAt c N

theorem local_clock (nn : 0 ≤ β) (clock : scheduled c I.vertices.length g book)
    (L : DP.Labels V) (i j : Nat) (a y : V) (w : Guess V) :
    let J := data c I L i j a y g β nn w
    let s := settings c I L i a y g β w
    book.limit = s.limit ∧ book.mesh = mesh s J ∧ book.times = s.m := by
  refine ⟨clock.1,?_,clock.2.2⟩
  rw [mesh,data_size]
  exact clock.2.1

theorem setup_data (c : Parameters) (I : Instance V) (L : DP.Labels V) (i j : Nat)
    (a y : V) (g : Rat) (nn : 0 ≤ β) (w : Guess V) :
    let x := L.vertex i
    let J := data c I L i j a y g β nn w
    let p := coord I a x (posts x y w) β (trim c I x g β w)
    setup J x x y g β c.M c.U c.D c.H c.K c.C (factor c.M c.F) (I.vertices.length+1) p =
      settings c I L i a y g β w := by
  simp only [setup,data_size,settings]

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
