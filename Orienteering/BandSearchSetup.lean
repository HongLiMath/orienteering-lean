import Orienteering.BandSearchTerms

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Poly
variable {C Q : Nat}

def ticks (M K C Q N : Nat) := (Q*(N+1))*Carve.Precision.factor N M (4*budget M K C)

def setup (I : Instance V) (a x y : V) (g β : Rat) (M U D H K C Q n : Nat) (p : V → Rat) : Settings V :=
  ⟨a,x,y,g,β,(C:Rat)*g,M,U,D,H,budget M K C,K,n,ticks M K C Q I.vertices.length,
    ((Q*(I.vertices.length+1):Nat):Rat)*((C:Rat)*g),p⟩

theorem ticks_poly (M K C Q : Nat) : Poly (ticks M K C Q) :=
  ((constant Q).times Poly.succ).times (Carve.Precision.factor_poly M _)

omit [DecidableEq V] in
theorem reaches (I : Instance V) (a x y : V) (g β : Rat) (M U D H K C Q n : Nat) (p : V → Rat) :
    let s := setup I a x y g β M U D H K C Q n p
    (s.m:Rat)*mesh s I = s.limit := by
  simp only [setup,mesh,ticks]
  rw [Rat.natCast_mul,Rat.mul_assoc,Carve.Precision.unit_eq]

theorem work (M U K C Q : Nat) :
    ∃ c d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a x y : V)
      (g β : Rat) (D H n : Nat) (p : V → Rat),
      (tables (setup I a x y g β M U D H K C Q n p) I).work ≤ c*(I.vertices.length+1)^d := by
  obtain ⟨c,d,h⟩ := tables_bound M U (ticks_poly M K C Q)
  exact ⟨c,d,fun V _ I _ _ _ _ _ _ _ _ _ => h V I _ rfl rfl rfl⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
