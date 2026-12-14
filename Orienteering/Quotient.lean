import Orienteering.Rank
import Orienteering.Track

namespace Orienteering.Prune

variable {V : Type} {G E : Graph V} {U J F D : Region V} {cs : Cells V} {es : Pairs V}

/-- Split a single cell along J. Each old crossing is still a crossing,
and the number of cells increases by only one. -/
theorem one_split (tree : Forest G F) (nodup : cs.Nodup) (apart : Apart cs)
    (d : D ∈ cs) (conn : ∀ C ∈ cs, C ≠ D → Connected G F C)
    (left : Connected G F (both D J)) (right : Connected G F (rest D J))
    (unique : NoRepeat es) (cross : ∀ e ∈ es, Cross G F cs e) :
    es.length ≤ cs.length := by
  classical
  let ds := cs.erase D
  let L := both D J
  let R := rest D J
  let ns := L :: R :: ds
  have lr : Away L R := fun _ l r => r.2 l.2
  have old : ∀ C ∈ ds, C ∈ cs ∧ C ≠ D := by
    intro C h
    exact ⟨List.mem_of_mem_erase h, fun eq => nodup.not_mem_erase (eq ▸ h)⟩
  have new : ∀ C ∈ cs, C ≠ D → C ∈ ds :=
    fun _ h ne => (List.mem_erase_of_ne ne).mpr h
  have other : ∀ C ∈ ds, Away D C :=
    fun _ c => apart d (old _ c).1 (old _ c).2.symm
  have dis : Apart ns := by
    intro A B a b ne
    simp only [ns,List.mem_cons] at a b
    rcases a with rfl | rfl | a <;> rcases b with rfl | rfl | b
    · exact (ne rfl).elim
    · exact lr
    · exact fun _ h => other _ b h.1
    · exact lr.flip
    · exact (ne rfl).elim
    · exact fun _ h => other _ b h.1
    · exact fun _ h t => other _ a t.1 h
    · exact fun _ h t => other _ a t.1 h
    · exact apart (old _ a).1 (old _ b).1 ne
  have connected : ∀ C ∈ ns, Connected G F C := by
    intro C c
    simp only [ns,List.mem_cons] at c
    rcases c with rfl | rfl | c
    · exact left
    · exact right
    · exact conn C (old _ c).1 (old _ c).2
  have map : ∀ v, (∃ C ∈ cs, C v) → ∃ C ∈ ns, C v := by
    rintro v ⟨C,c,cv⟩
    by_cases eq : C = D
    · subst C
      by_cases jv : J v
      · exact ⟨L,.head _,cv,jv⟩
      · exact ⟨R,.tail _ (.head _),cv,jv⟩
    · exact ⟨C,.tail _ (.tail _ (new _ c eq)),cv⟩
  have next : ∀ e ∈ es, Cross G F ns e := by
    intro e m
    have h := cross e m
    refine ⟨h.src,h.dst,h.edge,map _ h.hasL,map _ h.hasR,?_⟩
    intro C c l r
    simp only [ns,List.mem_cons] at c
    rcases c with rfl | rfl | c
    · exact h.sep _ d l.1 r.1
    · exact h.sep _ d l.1 r.1
    · exact h.sep _ (old _ c).1 l r
  have h := forest_rank tree (cs := ns) (by simp [ns]) dis connected unique next
  simp only [ns,ds,List.length_cons,List.length_erase_of_mem d] at h
  have := List.length_pos_of_mem d
  omega

def Inherited (G : Graph V) (U F : Region V) :=
  Sub F U ∧ ∀ D, Connected G U D → Connected G F D

theorem Inherited.remove {v : V} (h : Inherited G U F) (e : Leaf G F (one v)) :
    Inherited G U (rest F (one v)) := by
  obtain ⟨i,j,ij⟩ := e
  exact ⟨fun _ p => h.1 p.1, fun D c => (h.2 D c).remove ij⟩

theorem parts_connected (ref : Leaf E U J) (same : InsideEq E G U J)
    (kept : Inherited G U F) (conn : Connected E U D) :
    Connected G F (both D J) ∧ Connected G F (rest D J) := by
  obtain ⟨x,y,link⟩ := ref
  constructor
  · apply kept.2
    apply same.conn _ (fun _ _ _ _ h k => iff_of_true h.2 k.2)
    intro C a b ua ha ub hb ca cb
    obtain ⟨i,j,⟨ui,uj,ci,cj,ij⟩,di,dj⟩ :=
      conn.remove link.flip C a b ⟨ua,fun t => t ha.2⟩ ha.1 ⟨ub,fun t => t hb.2⟩ hb.1 ca cb
    exact ⟨i,j,⟨ui.1,uj.1,ci,cj,ij⟩,⟨di,Classical.byContradiction ui.2⟩,
      dj,Classical.byContradiction uj.2⟩
  · apply kept.2
    apply same.conn _ (fun _ _ _ _ h k => iff_of_false h.2 k.2)
    intro C a b ua ha ub hb ca cb
    obtain ⟨i,j,⟨ui,uj,ci,cj,ij⟩,di,dj⟩ :=
      conn.remove link C a b ⟨ua,ha.2⟩ ha.1 ⟨ub,hb.2⟩ hb.1 ca cb
    exact ⟨i,j,⟨ui.1,uj.1,ci,cj,ij⟩,⟨di,ui.2⟩,dj,uj.2⟩

theorem disconnected_spans (ref : Leaf E U J) (same : InsideEq E G U J)
    (kept : Inherited G U F) (conn : Connected E U D) (bad : ¬ Connected G F D) :
    (∃ i, F i ∧ D i ∧ J i) ∧ ∃ j, F j ∧ D j ∧ ¬ J j := by
  obtain ⟨l,r⟩ := parts_connected ref same kept conn
  constructor
  · apply Classical.byContradiction
    intro none
    apply bad
    intro C a b ua da ub db ca cb
    obtain ⟨i,j,c,di,dj⟩ := r C a b ua ⟨da,fun t => none ⟨a,ua,da,t⟩⟩
      ub ⟨db,fun t => none ⟨b,ub,db,t⟩⟩ ca cb
    exact ⟨i,j,c,di.1,dj.1⟩
  · apply Classical.byContradiction
    intro none
    apply bad
    have side : ∀ v, F v → D v → J v :=
      fun v f d => Classical.byContradiction fun t => none ⟨v,f,d,t⟩
    intro C a b ua da ub db ca cb
    obtain ⟨i,j,c,di,dj⟩ := l C a b ua ⟨da,side a ua da⟩ ub ⟨db,side b ub db⟩ ca cb
    exact ⟨i,j,c,di.1,dj.1⟩

end Orienteering.Prune
