import Orienteering.BandAxisFilter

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

variable (c : Parameters) (I : Instance V) (L : DP.Labels V) (i j : Nat)
  (a y : V) (g β : Rat) (nn : 0 ≤ β) (w : Guess V)

def data :=
  localMetric I L i j a (L.vertex i) (posts (L.vertex i) y w) β nn (trim c I (L.vertex i) g β w)

def settings :=
  let x := L.vertex i
  setup I x x y g β c.M c.U c.D c.H c.K c.C (factor c.M c.F) (I.vertices.length+1)
    (coord I a x (posts x y w) β (trim c I x g β w))

def recover :=
  restoreAt I a (L.vertex i) (posts (L.vertex i) y w) β (trim c I (L.vertex i) g β w)

def item :=
  request (settings c I L i a y g β w) (data c I L i j a y g β nn w) w
    (recover c I L i a y g β w) i j y

def batch :=
  (guesses I c.M c.U).map (item c I L i j a y g β nn)

theorem item_mem (h : Bounded c.M c.U w) :
    item c I L i j a y g β nn w ∈ batch c I L i j a y g β nn :=
  List.mem_map.mpr ⟨w,(guess_mem I).mpr h,rfl⟩

theorem batch_count :
    (batch c I L i j a y g β nn).length ≤ guessesBound c.M c.U I.vertices.length := by
  rw [batch,List.length_map]
  exact guesses_count ..

theorem data_size :
    (data c I L i j a y g β nn w).vertices = I.vertices :=
  let f := trim c I (L.vertex i) g β w
  (common_profiles (baseMetric I L i j (L.vertex i) f)
    (axis I a (L.vertex i) f) (L.vertex i) nn (posts (L.vertex i) y w)).1

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
