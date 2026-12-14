import Orienteering.CarveService

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}


variable {M k : Nat} {w : Plan V}

def radius (D L : Nat) (g : Rat) := (layers D L:Rat)*(10*g)

structure Valid (I : Instance V) (g α κ : Rat) (D L n M : Nat)
    (x y : V) (qs es : List (V × V)) (w : Plan V) : Prop where
  pins : w.pins ⊆ chain x es
  few : w.pins.length ≤ 3*M
  serve : ∀ (Z : List V) (A : V → Bool), w.pins ⊆ Z → (∀ x ∈ Z, A x) →
    ∃ walks, Service I g α κ n M x y qs es Z A (w.groups I g D L Z) w.links walks

omit [DecidableEq V] in
theorem pins_size (w : Plan V) (size : w.starts.length ≤ M)
    (small : w.keep.length + w.links.length ≤ w.starts.length) : w.pins.length ≤ 3*M := by
  simp only [Plan.pins,List.length_append,List.length_map]
  omega

theorem Directed.proposal (d : Directed I g n k x y qs es pieces)
    (bound : (2*qs.length+1)*k ≤ M) (small : M < L^4) (dp : 0 < D) (nn : 0 ≤ g)
    (lim : 4*radius D L g + 16*g ≤ κ) (pos : 0 ≤ κ) (cap : (K:Rat)*κ ≤ α) :
    ∃ w ∈ proposals I M, Valid I g α κ D L n M x y qs es w ∧
      Paid I w.links M (2*qs.length+1) D K g (radius D L g) := by
  have le : pieces.flatten.length ≤ M := by
    rw [← d.count] at bound
    exact Nat.le_trans d.size bound
  have lt := Nat.lt_of_le_of_lt le small
  have hp : 0 ≤ 10*g := by grind
  obtain ⟨us,ls,sel⟩ := select I hp nn dp lt K d.paths (fun _ m => (d.short _ m).span)
  have part := packed I hp dp (L := L) (xs := pieces.flatten.map Trip.src)
    (by rw [List.length_map]; exact lt) (n := pieces.flatten.length)
    (by rw [List.length_map]; exact Nat.le_refl _)
  let w := propose pieces.flatten us ls
  have size : w.starts.length ≤ M := by simpa only [w,propose,List.length_map] using le
  have s : w.keep.length + w.links.length ≤ w.starts.length := by
    simpa only [w,propose,List.length_map] using sel.size
  refine ⟨w,proposed I M size s,⟨sel.on_path d.tags,pins_size w size s,?_⟩,?_⟩
  · intro Z A hZ fix
    unfold w
    rw [propose_groups]
    exact ⟨_,d.service sel part le nn lim pos cap hZ fix⟩
  obtain ⟨u,v,a,b,h⟩ := sel.paid
  rw [d.count] at h
  exact ⟨u,v,Nat.le_trans a le,Nat.le_trans b le,h⟩

end Orienteering.Discount.Carve
