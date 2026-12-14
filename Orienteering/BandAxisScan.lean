import Orienteering.BandAxisInterior
import Orienteering.BandAxisCredit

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


def scanInterior (c : Parameters) (I : Instance V) (a x y : V) (g β ρ : Rat)
    (nn : 0 ≤ β) (w : Guess V) (P : V → Bool) :=
  let K := interior (space c I a x y g β nn w) x y ρ P
  let N := I.vertices.length
  Cuts.catalog K w.fixed (coreJobs I K w) (ceiling c N g) (spacingAt c N g) (countAt c N)

/-- The catalogue for an interval is computed without either state.
Only the rewards away from the two ends have to agree. -/
theorem issue_core (c : Parameters) (I : Instance V) (a b : V) (base : Book V)
    (nn : 0 ≤ β) (gp : 0 < g) (k : 3 ≤ c.K) (kc : c.K ≤ c.C)
    (bd : (c.C:Rat)*g ≤ β) (scale : β ≤ (c.F:Rat)*((c.C:Rat)*g))
    (clock : scheduled c I.vertices.length g base)
    (bi : i ≤ base.ports.length+1) (bj : j ≤ base.ports.length+1)
    (y : V) (rn : 0 ≤ ρ) (zs : List V)
    (empty : base.queries = []) (P : V → Bool) (guessed : w ∈ guesses I c.M c.U) :
    let book := includeAll c I a b base g β nn
    let L := book.states I a b
    let x := L.vertex i
    let vs := route x y zs
    let J := data c I L i j a y g β nn w
    let s := settings c I L i a y g β w
    SameOutside (space c I a x y g β nn w) x y ρ (assigned L i j) P →
    L.past i ⊆ L.past j → (∀ v ∈ vs, v ∉ L.past i ∧ v ∈ L.past j) →
    Windows c I a x y g vs (gaps w.steps) w.steps es n → n ≤ c.M →
    es.Sublist (Prune.Path.steps x y zs) →
    Sampling c I x g β w vs → Contacts I a R β (posts x y w) vs →
    Ordered (I.d a) x y (posts x y w) (gaps w.steps) β →
    x = beginAt y w.steps → mandatory x y w ⊆ w.anchors →
    total (metric I) (links w.steps) ≤ (c.C:Rat)*g →
    Cuts.Around J x y ρ zs es (scanInterior c I a x y g β ρ nn w P) ∨
      Component I a b book (24*ρ+27*s.α) i j (reward I x y zs)
        (referenceAt I a y L i j zs) 0 (netCredit I x y β s.α w.steps) := by
  intro book L x vs J s agree nest own windows sz sub sample hit ord first pins cost
  have bound := (guess_mem I).mp guessed
  have mem := in_book c I a b base g nn bi bj y bound
  have merged := windows.merged nn gp k kc bd L i j hit sample
  obtain ⟨tp,kp,_⟩ := room gp k kc bd
  have prep := Windows.prepare (s := s) windows rfl rfl nn gp k kc bd L i j
    sample hit ord first pins cost rfl
  obtain ⟨count,price,walks,pl,part⟩ := prep
  have last := fixedAnchor (w := w) (v := y) (pins (.tail _ (.head _)))
  let us := posts x y w
  let W := space c I a x y g β nn w
  let K := interior W x y ρ P
  let mark := far W x y ρ
  have raw : J = Cuts.muted W (assigned L i j) := data_eq ..
  have core : Cuts.muted J mark = K := by rw [raw]; exact same_interior agree
  have close : Cuts.closeToEnds J mark x y ρ := by rw [raw]; exact near_ends W x y ρ (assigned L i j)
  have test : job (Cuts.muted J mark) w.fixed ∈ coreJobs I K w := by
    rw [core]
    exact .tail _ (.head _)
  have high : top s.limit book.tasks ≤ top s.limit (coreJobs I K w) :=
    core_top (top_book c I a b g nn base empty s.limit) _ _
  have ap := (spacing c.M gp k kc).2.2.1
  have diam := local_bound nn (Rat.le_of_lt ap) scale L i j a x y
    (f := trim c I x g β w) (fun v m => ((trim_iff ..).mp m).1) bound (us := us) rfl
  have z := install_core (I := J) (J := I) (i := i) (j := j) (a₀ := a) (b₀ := b)
    (y₀ := y) (n := I.vertices.length+1) (zs := zs) (qs := es) (es := es)
    (walks := walks) (book := book) (o := zs) (ρ := ρ) (saved := netCredit I x y β s.α w.steps)
    (restore := recover c I L i a y g β w)
    x x y β bound (Nat.succ_pos _) gp k kc diam c.D c.H s.p mark (coreJobs I K w)
  dsimp only at z
  have eq : setup J x x y g β c.M c.U c.D c.H c.K c.C (factor c.M c.F) (I.vertices.length+1)
      s.p = s := setup_data c I L i j a y g nn w
  rw [eq] at z
  have ⟨cl,cm,ct⟩ := local_clock (book := book) nn clock L i j a y w
  have keep := sample.keeps tp kp
  obtain ⟨len,re⟩ := same_comparison nn hit keep own
  change length J x y zs = length I x y zs at len
  have atX : s.p s.x = I.d a s.x := coord_eq hit keep (x := x) (.head _)
  have atY : s.p s.y = I.d a s.y :=
    coord_eq hit keep (x := x) (show y ∈ route x y zs by simp [route])
  have result := z mem cl cm ct pl price (Nat.le_trans count sz) part sample.on_route sub last rn merged merged
    (location (s := s) (b := b) (ports := book.ports) (i := i) (j := j) nn hit keep bj rfl nest rfl rfl w)
    re (show length J x y zs ≤ length I x y zs by rw [len]; exact Rat.le_refl)
    (fun none => ⟨windows.no_steps none,windows.no_steps none⟩)
    (credit_bound (s := s) (congrArg List.length (data_size c I L i j a y g β nn w)) atX atY (reversal_distances nn L i j hit keep windows.contents.2.1))
    close test high
  have step : mesh s J = spacingAt c I.vertices.length g := cm.symm.trans clock.2.1
  rw [step,core] at result
  exact result


end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
