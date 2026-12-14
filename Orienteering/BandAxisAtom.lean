import Orienteering.BandAxisPay

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace RouteTable
open Program
variable {N : Program.Network V} {L : DP.Labels V} {i j t₁ t₂ : Nat} {b : V}
  {e : DP.Arc V} {l : DP.Labels V} {ss : List (DP.Slot V)}
  {arcs : List (DP.Arc V)} {P : DP.Graph V} {entry : DP.Entry V} {R h : Rat}

variable {D : DP.Labels (Node V m)} {net : Program.Network (Node V m)}
  {menu : List (DP.Slot (Node V m))} {chosen : List (DP.Arc (Node V m))}
  {cols : List (Column (Node V m))} {ref fee price₁ price₂ : Rat}
  {book : Book (Node V m)} {lo hi : Strip.State V}

variable {q q' w w' price price' ref' fee' : Rat} {p : Nat}
  {arc : DP.Arc V} {menu₁ menu₂ : List (DP.Slot V)}

variable {c : Parameters} {g β ρ : Rat} {nn : 0 ≤ β} {d₀ : Draft V}
  {o : List V} {BK : Book V}

variable {d' : Draft (Node V m)} {ε save : Rat}

variable {cs ds : List (Column (Node V m))} {save' : Rat} {xs ys : List V}
variable {area : Area I a R}


theorem singleton_value (I : Instance V) (x : V) (m : Nat) :
    value (subdivide I m) [.inl x] = value I [x] := by
  suffices ∀ vs : List V, ∀ ls : List (V × V × Fin m),
      Orienteering.collect (subdivide I m) [.inl x] (vs.map Sum.inl ++ ls.map Sum.inr) =
        Orienteering.collect I [x] vs from this I.vertices _
  intro vs ls
  induction vs with
  | nil =>
    induction ls with
    | nil => rfl
    | cons z ls ih =>
      rw [List.map_cons,List.map_nil,List.nil_append,Orienteering.collect]
      simp only [List.map_nil,List.nil_append,Orienteering.collect] at ih
      simp [ih,Orienteering.collect,Rat.zero_add]
  | cons z vs ih =>
    rw [List.map_cons,List.cons_append,Orienteering.collect,Orienteering.collect,ih]
    simp only [List.mem_singleton,Sum.inl.injEq]
    rfl

theorem funded_single (d' : Draft (Node V m)) (pn : 0 < n) (pos : 0 ≤ R)
    (ed : Strip.Ends (Strip.loc a b lo) (Strip.loc a b hi) [x])
    (ok : Strip.Inside I a lo hi [x]) :
    funded I a b d' n R ε area lo hi [x] := by
  obtain ⟨_,he⟩ := ed.1
  have src := (List.cons.inj he).1.symm
  have dst := Strip.end_single ed.2
  have inx := ok x (.head _)
  have inner := up_inside inx m
  let J := subdivide I m
  let A : Node V m := .inl a
  let Z : Node V m := .inl b
  have ed' : Strip.Ends (Strip.loc A Z (up m lo)) (Strip.loc A Z (up m hi)) [.inl x] := by
    dsimp only [A,Z]
    rw [up_loc,up_loc,src,dst]
    exact ⟨⟨[],rfl⟩,⟨[],rfl⟩⟩
  have p := (one_vertex (R' := R) ed' (past_pair inner)
    (by simpa [Strip.Inside] using inner) d' ε).2
  rw [port_node] at p
  dsimp only [A,Z] at p
  rw [up_loc,dst,singleton_value] at p
  simp only [List.singleton_append,Strip.along,self_step,self_fee,Rat.zero_add] at p
  apply pay d' [] pn pos (K := 1) (ref := 0) (save := 0) (by omega)
    (past_pair inx) inx src dst _ _ rfl _ _ p rfl
  · apply Rat.le_antisymm <;> apply value_mono <;> simp [route]
  · rw [Strip.along,length,I.diag]; grind
  · simp [width]
  simp [allowance,area.single,Rat.zero_add,Grid.unit_pos I pos]

end RouteTable

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
