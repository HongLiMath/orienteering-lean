import Orienteering.BandAxisDivide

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

def Divides (I : Instance V) (a b : V) (book : Book V) (β ρ : Rat) (D : List V)
    (i j : Nat) (lo hi : Strip.State V) (x y : V) (vs : List V) (es : Pairs V) :=
  ∃ (l : List V) (u v : V) (r : List V) (k : Nat) (φ : V → Bool),
    vs = (l++[u])++v::r ∧
    (∀ z ∈ l++[u], φ z = φ u) ∧ (∀ z ∈ v::r, φ z ≠ φ u) ∧
    (∀ e ∈ es, φ e.1 = φ e.2) ∧
    PlacedAt I a b book β ρ D i k lo (.before u v) x u (l++[u]) ∧
    PlacedAt I a b book β ρ D k j (.after u v) hi v y (v::r)

theorem split_at_state (nn : 0 ≤ β) (rn : 8*γ ≤ ρ) (pos : 0 ≤ γ) (scale : γ ≤ R)
    (hit : Contacts I a R β (posts x y w) (route x y zs))
    (keep : ∀ z ∈ route x y zs, trim c I x g β w z)
    (lim : Exterior I a γ (route x y zs) es)
    (size : (posts x y w).length ≤ 2*c.M)
    (cut : Cuts.Around (space c I a x y g β nn w) x y ρ zs es (allScans c I a g β ρ nn)) :
    let book := build c I a b g β ρ nn
    let D := posts x y w
    PlacedAt I a b book β ρ D i j lo hi x y (route x y zs) →
    Divides I a b book β ρ D i j lo hi x y (route x y zs) es := by
  intro book D ad
  obtain ⟨φ,m,_,once,clear,safe⟩ := cut
  obtain ⟨l,u,v,r,eq,left,right⟩ := Cuts.split_once once
  have ed := Strip.route_ends x y zs
  rw [eq] at hit keep lim ad ed
  obtain ⟨el,er⟩ := Strip.restrict_ends ed
  have ll (z) (mz : z ∈ l++[u]) : φ z = φ x := by have := left z mz; grind
  have rr (z) (mz : z ∈ v::r) : φ z ≠ φ x := by have := right z mz; grind
  have here : List.IsInfix [u,v] ((l++[u])++v::r) := ⟨l,r,by simp⟩
  have free (e : (u,v) ∈ es) : False := by
    have d : φ u = φ v := safe (u,v) e
    exact rr v (.head _) (d.symm.trans (ll u (List.mem_append.mpr (.inr (.head _)))))
  obtain ⟨k,s,t⟩ := children nn rn pos scale hit keep (lim u v here free) size clear
    (Strip.endpoints el).1 (Strip.endpoints er).2 ll rr m ad
  have atU := ll u (List.mem_append.mpr (.inr (.head _)))
  exact ⟨l,u,v,r,k,φ,eq,fun z mz => (ll z mz).trans atU.symm,
    fun z mz => by rw [atU]; exact rr z mz,safe,s,t⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
