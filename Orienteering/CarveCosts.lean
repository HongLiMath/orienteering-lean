import Orienteering.CarveDP

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}

open Loops Growth.Cuts Refine Reserve
variable {t lam b : Rat} {S P : List V} {mask : V → Bool} {u v : V}

open Prune.Path Param Growth.Completion
variable {a₀ : V} {l r₁ η limit δ ε : Rat} {M p₀ : Nat}
  {links : List (V × V)} {gs : List (Group V)} {walks : Group V → List (V × V)}
  {js : List Job} {s₀ : Growth.State V}

open Growth.Completion.Restricted.Series.Landmarks

namespace Scales
variable {E q d extra : Nat} {R : Rat} (s : Scales (extra+3) (variationFactor q) E)
    {vs : List V} {finish : V} {i j : Strip.State V} {other : List V}


open Program Poly

def fieldSize (N : Nat) := (portTotal N + 1) + (arcsBound N + s.extraCount N)

theorem fieldSize_poly : Poly s.fieldSize :=
  (ports_poly.plus (constant 1)).plus (arcs_poly.plus s.extra_poly)

theorem fieldSize_bound (I : Instance V) :
    Counts I (s.network I) (s.fieldSize I.vertices.length) := by
  intro a b _ R _
  refine ⟨?_,Nat.le_trans (s.network_count I a b R) (Nat.le_add_left _ _)⟩
  unfold fieldSize
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  rw [network]
  split
  · exact Nat.succ_le_succ (simple_count I a b R (outside R)).1
  exact Nat.zero_le _

def largeSize (q d N : Nat) :=
  let c := settingFor q d 0
  c.portCount N + 1 + c.arcCount N

theorem largeSize_poly (q d : Nat) : Poly (largeSize q d) := by
  let c := settingFor q d 0
  exact (c.port_poly.plus (constant 1)).plus c.arc_poly

theorem largeSize_bound (I : Instance V) (q d : Nat) :
    Counts I (networks I (settingFor q d)) (largeSize q d I.vertices.length) := by
  intro a b _ R _
  rw [networks]
  split
  · rename_i pos
    let c := settingFor q d R
    have pc := c.port_count I a b R
    have ac := c.arc_count (settings q d pos).wp I a b pos
    exact ⟨Nat.le_trans (Nat.succ_le_succ pc) (Nat.le_add_right _ _),
      Nat.le_trans ac (Nat.le_add_left _ _)⟩
  exact ⟨Nat.zero_le _,Nat.zero_le _⟩

def scansFor (I : Instance V) (a b : V) :=
  Program.scans (Program.family I (s.network I) (Grid.size I) a b) +
  Program.scans (Program.family I (networks I (settingFor q s.fineDepth)) (Grid.size I) a b)

def scanCap (N : Nat) :=
  inspectionsFor s.fieldSize N + inspectionsFor (largeSize q s.fineDepth) N

theorem scanCap_poly : Poly s.scanCap :=
  (inspections_poly s.fieldSize_poly).plus (inspections_poly (largeSize_poly q s.fineDepth))

theorem scans_le (I : Instance V) (a b : V) (ne : a ≠ b) :
    s.scansFor I a b ≤ s.scanCap I.vertices.length :=
  Nat.add_le_add (query_bound I _ (Nat.le_refl _) (s.fieldSize_bound I) ne)
    (query_bound I _ (Nat.le_refl _) (largeSize_bound I q s.fineDepth) ne)

theorem uniform_scans :
    ∃ C k : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V), a ≠ b →
      s.scansFor I a b ≤ C*(I.vertices.length+1)^k := by
  obtain ⟨C,k,h⟩ := s.scanCap_poly
  exact ⟨C,k,fun _ _ I a b ne => Nat.le_trans (s.scans_le I a b ne) (h _)⟩

end Scales

end Orienteering.Discount.Carve
