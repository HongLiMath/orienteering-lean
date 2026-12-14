import Orienteering.MixTrees

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

namespace Mix
open Restricted
variable {b a : Wood V} {l r η limit : Rat} {u : Rat} {js : List Job} {m k : Nat}
  {pre post ds : List (Frame V)} {d : Frame V} {c : V → V} {C B X : Region V}

open Classical
noncomputable section
variable {ac cs cold rest : Cells V} {J : Region V → Prop} {anchors : List V}
  {ε : Rat} {K Y : Region V} {g : Wood V} {n : Nat}


/-- Retain exactly the edges crossing some listed cell. During the
initial part of growth, the cells need not cover the whole tree. -/
def exits (cs : Cells V) (e : V × V) :=
  ∃ D ∈ cs, ¬ (D e.1 ↔ D e.2)

def leaving (cs : Cells V) (es : Pairs V) :=
  es.filter fun e => decide (exits cs e)

section
omit [DecidableEq V]

theorem leaves {e : V × V} : e ∈ leaving cs es ↔ e ∈ es ∧ exits cs e := by
  simp [leaving]

theorem count_exits (dis : Apart cs) (m : D ∈ cs) (es : Pairs V) :
    count D es = (deg (leaving cs es) D : Rat) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change indicator D e + count D es = _
    rw [ih]
    have equiv : (exits cs e ∧ touches D e) ↔ ¬ (D e.1 ↔ D e.2) := by
      refine ⟨?_,fun a => ⟨⟨D,m,a⟩,by unfold touches; grind⟩⟩
      rintro ⟨⟨C,b,o⟩,hit⟩ eq
      have a : D e.1 ∧ D e.2 := by unfold touches at hit; grind
      by_cases p : D = C
      · subst C; exact o (iff_of_true a.1 a.2)
      exact o (iff_of_false (dis m b p a.1) (dis m b p a.2))
    simp only [deg,number,leaving,List.filter_cons,decide_eq_true_eq,indicator]
    split <;> split <;> (try rw [List.filter_cons]) <;>
      (try simp only [decide_eq_true_eq]) <;> (try split) <;>
      (try simp only [List.length_cons,Rat.natCast_add]) <;> grind

theorem mass_exits (dis : Apart cs) (sub : ac ⊆ cs) (es : Pairs V) :
    total (fun D => count D es) ac = (mass (leaving cs es) ac : Rat) := by
  induction ac with
  | nil => rfl
  | cons D ac ih =>
    rw [total,count_exits dis (sub (.head _)),ih (fun _ m => sub (.tail _ m)),mass,
      Rat.natCast_add]

/-- The exceptional edge can occur in either orientation but cannot
occur twice. All remaining edges belong to the reference forest. -/
theorem extra_rank (tree : Forest E full) (ne : cs ≠ []) (dis : Apart cs)
    (conn : ∀ D ∈ cs, Connected E full D)
    (uniq : NoRepeat es) (all : ∀ e ∈ es, E.edge e.1 e.2 → Cross E full cs e)
    (old : ∀ e ∈ es, (plus E x y).edge e.1 e.2) :
    es.length ≤ cs.length := by
  let pred := fun e : V × V => decide (E.edge e.1 e.2)
  have size := forest_rank tree ne dis conn (es := es.filter pred)
    (List.Pairwise.sublist List.filter_sublist uniq)
    (fun e m => all _ (List.mem_filter.mp m).1 (of_decide_eq_true (List.mem_filter.mp m).2))
  have one : ∀ a ∈ es, ∀ b ∈ es, ¬ E.edge a.1 a.2 → ¬ E.edge b.1 b.2 →
      (b.1 = a.1 ∧ b.2 = a.2) ∨ (b.1 = a.2 ∧ b.2 = a.1) := by
    intro a ma b mb
    have u := old a ma
    have v := old b mb
    simp only [plus] at u v
    grind
  have bound : es.length ≤ (es.filter pred).length + 1 := by
    clear size old all
    induction es with
    | nil => simp
    | cons a es ih =>
      obtain ⟨h,u⟩ := List.pairwise_cons.mp uniq
      simp only [List.filter_cons,pred,decide_eq_true_eq]
      split
      · have k := ih u (fun _ a _ b => one _ (.tail _ a) _ (.tail _ b))
        exact Nat.succ_le_succ k
      · next out =>
        have every : es.filter pred = es := by
          apply List.filter_eq_self.mpr
          intro b m
          exact decide_eq_true (Classical.byContradiction fun no =>
            h _ m (one _ (.head _) _ (.tail _ m) out no))
        exact Nat.le_of_eq (by rw [show es.filter (fun e => decide (E.edge e.1 e.2)) = es from every]; rfl)
  omega

end


end

end Mix

end Orienteering.Growth.Completion
