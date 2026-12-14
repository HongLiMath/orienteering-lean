import Orienteering.BandAxisKeep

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

open Carve
variable {pieces : List (List (Trip V))} {k : Nat} {T E : List (Trip V)}
  {clusters : List (List V)} {ds : Pairs V} {r : Rat} {plan₀ : Carve.Plan V}

variable {ps : List (Part V)} {bs : Pairs V} {o : List V}

omit [DecidableEq V] in
theorem transfer_order (eq : ∀ e ∈ qs, p e.1 = I.d a e.1)
    (ord : qs.Pairwise (fun e f => I.d a f.1 + 3*R ≤ I.d a e.1)) :
    qs.Pairwise (fun e f => p f.1 + 3*R ≤ p e.1) := by
  induction qs with
  | nil => exact .nil
  | cons e qs ih =>
    obtain ⟨l,r⟩ := List.pairwise_cons.mp ord
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp eq
    exact List.pairwise_cons.mpr ⟨fun f m => by rw [u,v f m]; exact l _ m,ih v r⟩

theorem cross_groups {gs : List (Group V)} (ok : Preserved I J a x y s.p vs bs)
    (sub : us ⊆ vs) (other : centres w.steps ⊆ vs)
    (far : ∀ u ∈ us, ∀ v ∈ centres w.steps, 8*s.g < I.d u v)
    (loc : ∀ j ∈ gs, ∀ u, j.zone.allowed u → ∃ z ∈ us, J.d z u ≤ 4*s.g) :
    ∀ j ∈ gs, ∀ l ∈ (board s J w).groups, Batch.Apart j l := by
  intro j m l n v lv rv
  obtain ⟨u,mu,d⟩ := loc _ m _ lv
  obtain ⟨b,mb,r⟩ := near_centre n rv
  have lo := ok.lower u (sub mu) b (other mb)
  have bad := far _ mu _ mb
  have tr := J.triangle u v b
  rw [J.symm v b] at tr
  grind

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
