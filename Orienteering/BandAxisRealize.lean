import Orienteering.BandAxisRecord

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

variable {U₁ : Type} {cs ds : List (Column U₁)} {choices : List (DP.Arc U₁)}


/-- A selected list can only be restored after the global price is
known. Keep a bound on the required table width after removing the
costs of the intervening long connectors. The number out bounds
the actual lines after recovery, separately from the number of columns. -/
def Realize (I : Instance V) (N : Program.Network V) (i j n : Nat) (h : Rat)
    (cs : List (Column U₁)) (ref fee : Rat) (out : Nat) :=
  ∀ α p q arcs, DP.Selection (row cs α p q).slots arcs →
    fee ≤ DP.cost arcs ∧
    (DP.cost arcs - fee + (cs.length:Rat)*tick n h ≤ Program.limit n h →
      Receipt I N i j (total Column.target cs) ref fee (DP.score arcs)
        (DP.cost arcs + (cs.length:Rat)*tick n h) out)

omit [DecidableEq V] in
theorem Realize.append (pn : 0 < n) (pos : 0 ≤ h)
    (l : Realize I N i p n h cs ref fee K) (r : Realize I N p j n h ds ref' fee' M) :
    Realize I N i j n h (cs++ds) (ref+ref') (fee+fee') (K+M) := by
  intro α x y arcs sel
  simp only [row,List.map_append] at sel
  obtain ⟨ls,rs,rfl,a,b⟩ := separate_choice sel
  obtain ⟨x₁,f₁⟩ := l α x y _ a
  obtain ⟨x₂,f₂⟩ := r α x y _ b
  have left := Rat.mul_nonneg (Rat.natCast_nonneg (a := cs.length)) (tick_spec pn pos).1
  have right := Rat.mul_nonneg (Rat.natCast_nonneg (a := ds.length)) (tick_spec pn pos).1
  rw [DP.cost,total_append,List.length_append,Rat.natCast_add,Rat.add_mul,DP.score,
    total_append,total_append]
  unfold DP.cost at x₁ x₂ f₁ f₂
  refine ⟨by grind,fun cap => ?_⟩
  have k := (f₁ (by grind)).append (f₂ (by grind))
  rw [show total DP.Arc.cost ls + (cs.length:Rat)*tick n h +
    (total DP.Arc.cost rs + (ds.length:Rat)*tick n h) =
    total DP.Arc.cost ls + total DP.Arc.cost rs +
      ((cs.length:Rat)*tick n h + (ds.length:Rat)*tick n h) by grind] at k
  exact k

omit [DecidableEq V] in
theorem Realize.finish (path : Realize I N 0 N.sink n h cs ref fee K)
    (same : ∀ c ∈ cs, Coherent (grid js limit η M) (top limit js) α c)
    (eq : total Column.target cs = q) (nn : 0 ≤ α)
    (reserve : total Column.base cs + α + (cs.length:Rat)*tick n h ≤ Program.reserve ref fee R)
    (cap : total Column.base cs + α - fee + (cs.length:Rat)*tick n h ≤ Program.limit n h)
    (size : K ≤ 2*B) : RecordAt I N B q ref fee R := by
  obtain ⟨x,y,_,arcs,sel,gain,cost⟩ := choose_stage same eq nn Rat.le_refl
  have got := (path α x y _ sel).2 (by grind)
  rw [eq] at got
  exact got.finish gain (by grind) size

end RouteTable

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
