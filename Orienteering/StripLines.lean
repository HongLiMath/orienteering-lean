import Orienteering.StripTable

namespace Orienteering.Strip
open DP Program Grid
variable {V : Type} (I : Instance V) [DecidableEq V] (P : Pool V) (a b : V) (R : Rat)

def reference (i j : State V) (vs : List V) :=
  along I.d vs - (I.d a (loc a b j) - I.d a (loc a b i))

def slot (e : Arc V) (q base : Rat) : Slot V := ⟨q,base,e,e,[e]⟩

def intervalLine (i j : State V) (vs p : List V) (save : Rat) : Line V :=
  let r := reference I a b i j vs
  let s := slot (segment I a b i j p) (value I vs) (2*r - save + unit I R)
  ⟨s,r,0,save,unit I R⟩

def linkLine (x y : V) : Line V :=
  let e := link I a x y
  ⟨slot e 0 e.cost,e.cost,e.cost,0,0⟩

theorem link_verified (x y : V) : Verified I 0 0 (linkLine I a x y) :=
  .connector rfl (.head _) rfl rfl rfl rfl rfl rfl

/-- Invariants for a sequence of lines, indexed by the actual list of
comparison vertices. The error is proportional to the number of vertices.
Only a piece containing a maximum deviation needs the positive saving. -/
structure Account (i j : State V) (vs : List V) (ls : List (Line V)) : Prop where
  entries : ∀ l ∈ ls, Verified I 0 0 l
  target : DP.target (ls.map Line.slot) = value I vs
  gain : value I vs ≤ hi (ls.map Line.slot)
  ref : total Line.reference ls = reference I a b i j vs
  fees : total Line.connector ls = along (fee I a R) vs
  error : total Line.error ls ≤ (vs.length : Rat) * unit I R
  nonneg : 0 ≤ total Line.saving ls
  saved : Hit I a R vs → R ≤ 2 * total Line.saving ls
  joins : Joins (network I P a b R) (encode I i) (encode I j) (ls.map Line.slot)
  count : ls.length + 1 ≤ 2*vs.length

variable {I P a b R} {i j : State V} {vs p : List V} {save : Rat}

theorem interval_verified
    (ends : Ends (loc a b i) (loc a b j) vs) (nd : vs.Nodup)
    {w : Transport.WindowFlow V} (plan : Plan I a R (loc a b i) (loc a b j) vs w save)
    (cost : length I (loc a b i) (loc a b j) p + Transport.volume I w.flow ≤
      2*along I.d vs + unit I R) :
    Verified I 0 0 (intervalLine I a b R i j vs p save) := by
  let x := loc a b i
  let y := loc a b j
  let l := intervalLine I a b R i j vs p save
  obtain ⟨o,same,dist,_⟩ := represent I ends nd
  have routePay := plan.routing cost
  rw [← dist] at routePay
  have record := routed I x y a o p (segment I a b i j p) rfl rfl routePay
  have choice : OrdinaryChoice I 0 l l.slot.before := by
    refine ⟨.head _,_,_,_,_,_,_,record,?_,?_,rfl,?_⟩
    · exact (same_visits I same).symm.trans (actual I x y o)
    · change length I x y o - (I.d a y - I.d a x) = along I.d vs - (I.d a y - I.d a x)
      rw [dist]
    · simp only [prices,wholeWindow,l,intervalLine]; grind
  exact .interval rfl rfl choice choice (.down Rat.le_refl)

theorem small_account (serves : Serves I P) (pos : 0 < R)
    (ends : Ends (loc a b i) (loc a b j) vs) (nd : vs.Nodup)
    (lim : Limited I a R vs) (sm : Small I a R vs)
    (sub : past I a i ⊆ past I a j) (inside : Inside I a i j vs) :
    ∃ ls, Account I P a b R i j vs ls := by
  obtain ⟨p,mem,fits,gain,w,s,plan,cost⟩ := serves a b R pos i j vs ends nd lim sm sub inside
  have nn : 0 ≤ R := by grind
  have arc := segment_mem I P a b R mem sub fits
  have line := interval_verified ends nd plan cost
  have len := List.length_pos_of_mem (endpoints ends).1
  refine ⟨[intervalLine I a b R i j vs p s],?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro l m; obtain rfl := List.mem_singleton.mp m; exact line
  · simp only [target,List.map_cons,List.map_nil,total,intervalLine,slot,Rat.add_zero]
  · simp only [hi,List.map_cons,List.map_nil,total,intervalLine,slot,segment,Rat.add_zero]
    exact gain
  · simp only [total,intervalLine,Rat.add_zero]
  · simp only [total,intervalLine,Rat.add_zero,(small_bound nn lim sm).1]
  · have ge := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr len) (unit_pos I nn)
    simp only [total,intervalLine]
    grind
  · simpa only [total,intervalLine,Rat.add_zero] using plan.nonneg
  · simpa only [total,intervalLine,Rat.add_zero] using plan.max
  · apply Joins.next (v := encode I j) _ (.empty _)
    intro e h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨arc,rfl,rfl⟩
  · simp only [List.length_cons,List.length_nil]
    omega

end Orienteering.Strip
