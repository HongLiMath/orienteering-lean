import Orienteering.BandAxisTableSize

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


omit [DecidableEq V] in
theorem Through.at_end (path : Through I N book n R ε 0 N.sink q ref fee save K M)
    (pos : 0 ≤ R) (pn : 0 < n) (nn : 0 ≤ ε) (cnt : K ≤ 2*n) (out : M ≤ 2*Grid.size I)
    (win : R/4 + ε + 2*((Grid.size I:Rat)*Grid.unit I R) ≤ save)
    (fit : Program.reserve ref fee R - fee ≤ Program.limit n R) :
    RecordAt I N (Grid.size I) q ref fee R := by
  obtain ⟨cs,real,same,eq,bound,len⟩ := path
  have size := Nat.le_trans len cnt
  have w := waste (I := I) pn pos size
  have room : total Column.base cs + ε + (cs.length:Rat)*tick n R ≤
      Program.reserve ref fee R := by unfold Program.reserve; grind
  exact real.finish (js := book.tasks) (limit := book.limit) (η := book.mesh) (M := book.times)
    same eq nn room (by grind) out

theorem Paid.record (routeOK : Paid I a b d₀ book (steps I m) R ε area .start .finish (route a b o))
    (marked : area.marks (route a b o)) (nn : 0 ≤ ε) (nd : (route a b o).Nodup)
    (rad : Grid.Maximum I a (Grid.pairs (route a b o)) R) :
    RecordAt I ((d₀.makeBook I a b).network I a b) (Grid.size I) (reward I a b o)
      (excess I a b o) (Grid.connectors I a R a b o) R := by
  obtain ⟨save,k,M,path,num,count,_,pay⟩ := routeOK
  have pos := Rat.le_of_lt (Grid.Maximum.guessed I rad).2
  have len : (route a b o).length ≤ Grid.size I := Nat.le_succ_of_le
    (nodup_bound _ _ nd (fun _ _ => I.complete _))
  obtain ⟨_,bd,_,pn⟩ := steps_bound I m
  have fit := table_fits pos rad.bound len bd pn
  have cols : k+1 ≤ steps I m := Nat.le_trans count (Nat.mul_le_mul_left _ len)
  have margin := pay marked
  have mul := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr len) (Grid.unit_pos I pos)
  have win : R/4 + ε + 2*((Grid.size I:Rat)*Grid.unit I R) ≤ save := by grind
  rw [port_finish] at path
  have recd := Through.at_end (N := (d₀.makeBook I a b).network I a b)
    path pos pn nn (by omega) (by omega) win fit
  rw [along_step,Strip.route_fees,I.diag,show I.d a b - 0 = I.d a b by grind] at recd
  exact recd

end RouteTable

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
