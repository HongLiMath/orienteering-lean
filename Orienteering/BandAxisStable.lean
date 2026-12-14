import Orienteering.BandAxisReuse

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

/-- A single choice of starts, requests and connectors works for every
later restriction preserving the distances on the window. -/
structure Stable (I : Instance V) (g α κ : Rat) (D H n M : Nat)
    (x y : V) (qs es : Pairs V) (w : Carve.Plan V) : Prop where
  path : Trail x y es
  bound : w.starts.length ≤ M
  size : w.keep.length+w.links.length ≤ w.starts.length
  pins : w.pins ⊆ chain x es
  froms : ∀ e ∈ w.links, e.1 ∈ w.starts
  near : ∀ e ∈ es, ClosePair I g w.starts e
  serve : ∀ J : Instance V, Agrees I J (chain x es) → Valid J g α κ D H n M x y qs es w

theorem stable_plan (d : Directed I g n k x y qs es pieces) (path : Trail x y es)
    (bound : (2*qs.length+1)*k ≤ M) (small : M < H^4) (dp : 0 < D) (nn : 0 ≤ g)
    (lim : 4*Carve.radius D H g + 16*g ≤ κ) (pos : 0 ≤ κ) (cap : (K:Rat)*κ ≤ α) :
    ∃ w ∈ proposals I M, Stable I g α κ D H n M x y qs es w ∧
      Carve.Paid I w.links M (2*qs.length+1) D K g (Carve.radius D H g) := by
  have le : pieces.flatten.length ≤ M := by
    rw [← d.count] at bound
    exact Nat.le_trans d.size bound
  have lt := Nat.lt_of_le_of_lt le small
  have hp : 0 ≤ 10*g := by grind
  obtain ⟨us,ls,sel⟩ := Carve.select I hp nn dp lt K d.paths (fun _ m => (d.short _ m).span)
  let w := propose pieces.flatten us ls
  have size : w.starts.length ≤ M := by simpa only [w,propose,List.length_map] using le
  have s : w.keep.length + w.links.length ≤ w.starts.length := by
    simpa only [w,propose,List.length_map] using sel.size
  have pins : w.pins ⊆ chain x es := sel.on_path d.tags
  refine ⟨w,proposed I M size s,⟨path,size,s,pins,?_,fun _ m => close_pair d m,?_⟩,?_⟩
  · intro e m
    exact List.mem_map.mpr (sel.links e m).1
  · intro J agree
    refine ⟨pins,pins_size w size s,?_⟩
    intro Z A hZ fix
    have starts : Agrees I J (pieces.flatten.map Trip.src) :=
      agree.sub (fun _ m => pins (List.mem_append.mpr (.inl m)))
    have updated := same_selected sel d.tags agree
    rw [← same_pack starts (10*g) D H pieces.flatten.length] at updated
    have part := packed J hp dp (L := H) (xs := pieces.flatten.map Trip.src)
      (by rw [List.length_map]; exact lt) (n := pieces.flatten.length)
      (by rw [List.length_map]; exact Nat.le_refl _)
    unfold w
    rw [propose_groups]
    exact ⟨_,(same_directed d path agree).service updated part le nn lim pos cap hZ fix⟩
  obtain ⟨u,v,a,b,h⟩ := sel.paid
  rw [d.count] at h
  exact ⟨u,v,Nat.le_trans a le,Nat.le_trans b le,h⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
