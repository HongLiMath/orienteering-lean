import Orienteering.CarvePlan
import Orienteering.SeriesLayout

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}


/-- The precision and the group diameter are fixed before the anchors
and permanent vertices of the enclosing interval are known. -/
structure Service (I : Instance V) (g α κ : Rat) (n M : Nat)
    (x y : V) (qs es : List (V × V)) (Z : List V) (A : V → Bool)
    (js : List (Group V)) (links : List (V × V))
    (walks : Group V → List (V × V)) : Prop where
  localJobs : ∀ j ∈ js, Local I A Z κ α j
  apart : Batch.Disjoint js
  skip : ∀ j ∈ js, ∀ v ∈ Z, ¬j.zone.vet v
  applies : Batch.applies js walks n
  margin : Batch.Margin I js walks Z (2*g)
  inside : Batch.Contained (js.flatMap walks) es
  net : ∀ v, total (divergence v) (js.flatMap Group.qs ++ links) =
    total (divergence v) (requests x y qs)
  ends : ∀ e ∈ links, A e.1 ∧ e.1 ∈ Z ∧ A e.2 ∧ e.2 ∈ Z
  near : ∀ j ∈ js, ∀ u, j.zone.allowed u → ∃ z ∈ chain x es, I.d z u ≤ 4*g

  size : (js.flatMap Group.qs).length + links.length ≤ M
  direct : total (metric I) (js.flatMap Group.qs) ≤ (M:Rat)*(2*g)

theorem near_jobs (tag : Tagged (chain x es) ts)
    (part : Packed I h r D (ts.map Trip.src) cs) (mj : j ∈ jobs I g Z qs cs)
    {u : V} (ok : j.zone.allowed u) : ∃ z ∈ chain x es, I.d z u ≤ 4*g := by
  obtain ⟨⟨c,mc,rfl⟩,_⟩ := job_mem.mp mj
  obtain ⟨z,mz,le⟩ := area_mem.mp ok
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp (part.from_list mc mz)
  exact ⟨_,(tag t mt).1,le⟩

variable {M k : Nat} {ls : List (V × V)}

theorem Directed.service (d : Directed I g n k x y qs es pieces)
    (sel : Selected I g r D K pieces.length cs pieces.flatten us ls)
    (p : Packed I (10*g) r D (pieces.flatten.map Trip.src) cs)
    (size : pieces.flatten.length ≤ M) (nn : 0 ≤ g)
    (lim : 4*r+16*g ≤ κ) (pos : 0 ≤ κ) (cap : (K:Rat)*κ ≤ α)
    (hZ : (propose pieces.flatten us ls).pins ⊆ Z) (fix : ∀ x ∈ Z, A x) :
    Service I g α κ n M x y qs es Z A (jobs I g Z (us.map edge) cs) ls (pathsFor us) := by
  have sh : ∀ t ∈ us, Short I g n t := fun _ m => d.short _ (sel.sub.subset m)
  have tag := propose_tag hZ
  have ll := (sel.requests p nn Z).length_eq
  have size' : us.length + ls.length ≤ M := Nat.le_trans sel.size size
  refine ⟨sel.local_jobs p nn sh tag fix lim pos cap,disjoint p.sep nn _ _,
    skip _ _ _ _ _,applies nn sh _ _,margin nn sh tag _,?_,?_,?_,?_,?_,?_⟩
  · intro f nonneg sym
    rw [← d.cost f sym]
    exact sel.contained p nn Z f nonneg sym
  · intro v
    rw [sel.balance p nn Z,d.net]
  · intro e m
    have u := Plan.endpoints hZ (e := e) (List.mem_append.mpr (.inr m))
    exact ⟨fix _ u.1,u.1,fix _ u.2,u.2⟩
  · exact fun _ mj _ ok => near_jobs d.tags p mj ok
  · rw [ll,List.length_map]
    exact size'
  rw [perm_total (sel.requests p nn Z)]
  have cheap := list_price (us.map edge) (metric I) (p := 2*g) (by
    intro e m
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
    exact (sh t mt).span)
  rw [List.length_map] at cheap
  exact Rat.le_trans cheap (Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (show us.length ≤ M by omega)) (by grind))

theorem Service.demand {js : List (Group V)} {walks : Group V → List (V × V)} {a₀ : V}
    (s : Service I g α κ n M x y qs es Z A js ls walks)
    (spread : ∃ R, (∀ z ∈ qs, I.d z.1 z.2 ≤ R) ∧ Transport.Separated I a₀ R qs)
    (dev : ∀ z ∈ qs, 2*(I.d a₀ z.2 - I.d a₀ z.1) < I.d z.1 z.2) :
    Demand I A Z a₀ x y js ls qs :=
  ⟨fun e me => ⟨(s.ends e me).1,(s.ends e me).2.1⟩,s.net,spread,dev,fun u v => by
    change I.d a₀ v - I.d a₀ u ≤ I.d u v
    have := I.triangle a₀ u v
    grind⟩

end Orienteering.Discount.Carve
