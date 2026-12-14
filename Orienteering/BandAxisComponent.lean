import Orienteering.BandAxisSchedule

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

/-- This statement is phrased in the original metric. All local
distances, the restoration map, the multiplier schedule and the
endpoint price adjustment are determined by the generated query. -/
theorem install_item (c : Parameters) (nn : 0 ≤ β) (gp : 0 < g)
    (k : 3 ≤ c.K) (kc : c.K ≤ c.C) (scale : β ≤ (c.F:Rat)*((c.C:Rat)*g))
    (clock : scheduled c I.vertices.length g book)
    (bound : Bounded c.M c.U w) (bj : j ≤ book.ports.length+1) :
    let L := book.states I a b
    let x := L.vertex i
    let us := posts x y w
    let J := data c I L i j a y g β nn w
    let s := settings c I L i a y g β w
    let t := sampleTime c.M c.K c.C g
    item c I L i j a y g β nn w ∈ book.queries →
    L.past i ⊆ L.past j →
    (∀ v ∈ route x y zs, v ∉ L.past i ∧ v ∈ L.past j) →
    Contacts I a R β us (route x y zs) → (∀ v ∈ route x y zs, trim c I x g β w v) →
    (∀ e ∈ reversals w.steps, e.1 ∈ route x y zs ∧ e.2 ∈ route x y zs) →
    Placement J w.fixed (plan s J w) (board s J w) g t (rootRadius g) ((c.K:Rat)*g)
      s.α β (feeL x β) (feeR y β) w.anchors walks (I.vertices.length+1) →
    total (metric J) (board s J w).transitions ≤ s.α →
    (board s J w).units + (board s J w).transitions.length ≤ c.M →
    Batch.Contained ((board s J w).groups.flatMap walks) es →
    (∀ z, w.fixed z = true → z ∈ route x y zs) →
    es.Sublist (Prune.Path.steps x y zs) →
    w.fixed y = true → 0 ≤ ρ →
    Cuts.Covered J w.fixed t es → Cuts.Covered J w.fixed t qs →
    Cuts.Around J x y ρ zs qs (flags s J book.tasks s.limit (mesh s J) s.m) ∨
      Component I a b book (24*ρ+27*s.α) i j (reward I x y zs)
        (referenceAt I a y L i j zs) 0 (saving I β s.α w) := by
  intro L x us J s t mem nested own hits keep pairs pl cheap size part incl sub last rn merged prot
  have ap := (spacing c.M gp k kc).2.2.1
  have diam := local_bound nn (Rat.le_of_lt ap) scale L i j a x y
    (f := trim c I x g β w) (fun v m => ((trim_iff ..).mp m).1) bound (us := us) rfl
  have z := install (I := J) (J := I) (i := i) (j := j) (a₀ := a) (b₀ := b)
    (y₀ := y) (n := I.vertices.length+1) (zs := zs) (qs := qs) (es := es)
    (walks := walks) (book := book) (o := zs) (ρ := ρ) (saved := saving I β s.α w)
    (restore := recover c I L i a y g β w)
    x x y β bound (Nat.succ_pos _) gp k kc diam c.D c.H s.p
  dsimp only at z
  have eq : setup J x x y g β c.M c.U c.D c.H c.K c.C (factor c.M c.F) (I.vertices.length+1)
      s.p = s := setup_data c I L i j a y g nn w
  rw [eq] at z
  have ⟨cl,cm,ct⟩ := local_clock nn clock L i j a y w
  obtain ⟨len,re⟩ := same_comparison nn hits keep own
  change length J x y zs = length I x y zs at len
  have atX : s.p s.x = I.d a s.x := coord_eq hits keep (x := x) (.head _)
  have atY : s.p s.y = I.d a s.y :=
    coord_eq hits keep (x := x) (show y ∈ route x y zs by simp [route])
  exact z mem cl cm ct pl cheap size part incl sub last rn merged prot
    (location (s := s) (b := b) (ports := book.ports) (i := i) (j := j) nn hits keep bj rfl nested rfl rfl w)
    re (show length J x y zs ≤ length I x y zs by rw [len]; exact Rat.le_refl) (saved (s := s) nn atX atY (reversal_distances nn L i j hits keep pairs))

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
