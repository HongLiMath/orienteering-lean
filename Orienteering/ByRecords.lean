import Orienteering.StageProof

/-! End-to-end implication for unrounded networks. The concrete
builders in General and Adaptive discharge Records. Their costs are
analyzed separately in GeneralWork and AdaptiveWork. -/
namespace Orienteering.Program
open DP
variable {V : Type}

abbrev Builder (V : Type) := V → V → Rat → Network V

variable (I : Instance V) [DecidableEq V] (D : Builder V) (n : Nat)

def family : Family V := fun a b =>
  Grid.graphs I a b ++ (Grid.radii I).flatMap fun R =>
    (Grid.guesses I a).map (compile (D a b R) n)

def solve (s t : V) (B : Rat) := algorithm I (family I D n) s t B

/-- No comparison path or reward target is an input of D. Only the
analysis chooses a sequence of records to justify a comparison path. -/
def Records : Prop :=
  ∀ a b, a ≠ b → ∀ o, (route a b o).Nodup → ¬ Grid.Forward I a a b o →
    ∀ R, Grid.Maximum I a (Grid.pairs (route a b o)) R →
      (∃ l, Valid I a b (D a b R) l) ∧
      ∃ s ss, s.price = 0 ∧ Chain (reward I a b o) (lo s.slots) (s :: ss) ∧
        ∀ v ∈ s::ss, StageProof I (D a b R) n (reward I a b o) (excess I a b o)
          (Grid.connectors I a R a b o) R v

theorem decreasing (sufficient : Grid.size I ≤ n) (records : Records I D n)
    {a b : V} (ne : a ≠ b) {o : List V} (simple : (route a b o).Nodup)
    (back : ¬ Grid.Forward I a a b o) {R : Rat}
    (radius : Grid.Maximum I a (Grid.pairs (route a b o)) R) :
    ∃ w ∈ walks (family I D n) a b, reward I a b o ≤ reward I a b w ∧
      excess I a b w ≤ 2 * excess I a b o := by
  obtain ⟨⟨l,valid⟩,s,ss,initial,chain,stages⟩ := records a b ne o simple back R radius
  obtain ⟨h,hm,pos,le,margin⟩ := Grid.general_scale I simple radius
  let N := D a b R
  let g := compile N n h
  have member : g ∈ family I D n a b := List.mem_append.mpr (.inr
    (List.mem_flatMap.mpr ⟨R,(Grid.Maximum.guessed I radius).1,List.mem_map.mpr ⟨h,hm,rfl⟩⟩))
  have pn : 0 < n := Nat.lt_of_lt_of_le (Nat.succ_pos _) sufficient
  have ok : Sound I a b g := Labelled.sound I (valid.compile I pn pos)
  have sc : Scale g n (excess I a b o) h :=
    ⟨(tick_spec pn pos).2,.inr rfl,Rat.le_trans le
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr sufficient) pos)⟩
  obtain ⟨v,hv,es,sel,gain,budget⟩ :=
    combine s ss initial chain (fun v m => (stages v m).priced)
  have info := stages v hv
  have all : cost es ≤ limit n h := by
    have := sc.fits
    change 2 * excess I a b o ≤ limit n h at this
    have guard := margin_pays ok.scale sc margin (Nat.zero_le (2*n))
    unfold reserve at budget
    grind
  obtain ⟨p,run,dest,steps,credit,len⟩ := info.joins.run sel (valid.nonneg I) all
    _ _ _ info.count (Run.init (g := g)) rfl
  rw [List.append_nil] at run
  change p.credit = 0 + score es at credit
  change p.cost = 0 + cost es at len
  simp only [start,Nat.zero_add] at steps
  have rate := margin_pays ok.scale sc margin (show p.steps ≤ 2*n by rw [steps]; exact info.count)
  have total : p.cost + (p.steps : Rat)*g.unit ≤ 2 * excess I a b o := by
    unfold reserve at budget
    grind
  obtain ⟨w,hw,hg,hc⟩ := transfer I ok o p run dest (by grind) total sc.fits
  exact ⟨w,List.mem_flatMap.mpr ⟨g,member,hw⟩,hg,hc⟩

/-- The quota list is fixed before the comparison walk is chosen. -/
theorem quota_of_records (metric : ∀ x y, x ≠ y → 0 < I.d x y)
    (sufficient : Grid.size I ≤ n) (records : Records I D n) :
    Covers I (walks (family I D n)) := by
  intro a b ne o simple
  by_cases inc : Grid.Forward I a a b o
  · obtain ⟨g,member,⟨l,lab⟩,witness⟩ := Grid.increasing I a b o simple inc
    obtain ⟨w,m,gain,cost⟩ := list_of_witness I (Labelled.sound I lab) witness
    exact ⟨w,List.mem_flatMap.mpr ⟨g,List.mem_append.mpr (.inl member),m⟩,gain,cost⟩
  rcases Grid.pick_radius I a (Grid.pairs (route a b o)) with no | ⟨R,radius⟩
  · exact (inc (Grid.no_deviation I metric a a b o simple no)).elim
  · exact decreasing I D n sufficient records ne simple inc radius

theorem main_of_records (metric : ∀ x y, x ≠ y → 0 < I.d x y)
    (sufficient : Grid.size I ≤ n) (records : Records I D n)
    (s t : V) (B : Rat) (hB : I.d s t ≤ B) :
    length I s t (solve I D n s t B) ≤ B ∧
    optimum I s t B ≤ 2 * reward I s t (solve I D n s t B) :=
  main_of_covers I _ (quota_of_records I D n metric sufficient records) s t B hB

def graphCount (m : Nat) := m*m + m*m*(m*m)

theorem sizes (sufficient : Grid.size I ≤ n) :
    FamilySize (family I D n) (graphCount I.vertices.length) (columns n) := by
  intro a b ne
  obtain ⟨upper,cap⟩ := Grid.graphs_size I a b ne
  constructor
  · rw [family,List.length_append]
    apply Nat.add_le_add upper
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Grid.radius_count I))
    apply flat_bound
    intro R _
    rw [List.length_map]
    exact Grid.guess_count I a
  · intro g mem
    rcases List.mem_append.mp mem with inc | gen
    · exact Nat.le_trans (cap g inc) (Nat.mul_le_mul (Nat.mul_le_mul_left _ sufficient) sufficient)
    · obtain ⟨R,_,guess⟩ := List.mem_flatMap.mp gen
      obtain ⟨h,_,rfl⟩ := List.mem_map.mp guess
      exact Nat.le_refl _

/-- A bound on the size of the returned lists, with no premise about
the generation time or even the correctness of the networks. -/
theorem output_size (sufficient : Grid.size I ≤ n) :
    SizeBound (walks (family I D n)) (graphCount I.vertices.length * (columns n + 1))
      I.vertices.length :=
  list_bound I _ (sizes I D n sufficient)

end Orienteering.Program
