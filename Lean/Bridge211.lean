import Upper211

/-! Section 211. Exact five-pair criterion for degree seven. -/
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210
noncomputable section
namespace Sect211
set_option maxHeartbeats 1700000
variable {V : Type} {A : Set (P V)} {d b t h : ℕ} {w x y q p : P V}
  {S R Y : List (P V)} {L : Test V} 

variable {j k r m : ℕ} {a : ℕ → P V} {g g' : ℕ → Groups V}

lemma equalSum (v : ∀ y ∈ S, Dv A d (w*(y-x))) :
    Dv A d (w*el S 1 - C (S.length:K)*(w*x)) := by
  induction S with
  | nil => simp [el]; exact .zero
  | cons y S ih =>
    have r := ih (fun y hy => v y (List.mem_cons_of_mem _ hy))
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,map_add,map_one,el,el0]
    convert r.add (v y (by simp)) using 1; ring

lemma equalDrop (s : Signs A d S) (zrow : Dv A d (w*el S 1))
    (blk : Block A d w S 1) (nz : (S.length : K) ≠ 0)
    (bd : w.totalDegree+2 ≤ d) : Dv A d w := by
  classical
  cases S with
  | nil => simp at nz
  | cons x T =>
    have v : ∀ y ∈ x::T, Dv A d (w*(y-x)) := by
      intro y m'
      rcases List.mem_cons.mp m' with rfl|my
      · rw [sub_self,mul_zero];exact .zero
      have u : (x::T).Perm (y::x::T.erase y) :=
        ((List.perm_cons_erase my).cons x).trans (List.Perm.swap ..)
      simpa only [mul_one] using blk _ (.step u (.nil _))
    have z := minus zrow (equalSum v)
    rw [sub_sub_cancel] at z
    have t' := cmul ((↑(x::T).length:K)⁻¹) z
    rw [← mul_assoc,← map_mul,inv_mul_cancel₀ nz,map_one,one_mul] at t'
    obtain ⟨lx,hx⟩ := s x (by simp)
    have f := times t' x ((Nat.add_le_add lx (bmul le_rfl lx)).trans (by omega))
    have y' := times hx w ((Nat.add_le_add le_rfl (hh lx)).trans bd)
    convert minus f y' using 1;unfold H;ring

/-- One step of descent when the number of unused letters is a unit. -/
theorem descend (s : Signs A d S) (pa : Pair S j p) (len : S.length=2*j+m)
    (zrow : Dv A d (w*el S 1)) (bd : w.totalDegree+j+2 ≤ d)
    (nz : (m:K) ≠ 0) (blk : Block A d w S (j+1)) : Dv A d (w*p) := by
  induction pa generalizing w with
  | nil B =>
    rw [mul_one]
    apply equalDrop s zrow blk _ (by omega)
    simpa only [len,mul_zero,zero_add] using nz
  | @step B B' x y v j seq part ih =>
    have sg := s.restrict seq.symm.subset
    have sd := sg.restrict (show B' ⊆ x::y::B' from fun _ mr =>
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mr))
    obtain ⟨lx,hx⟩ := sg x (by simp)
    obtain ⟨ly,hy⟩ := sg y (by simp)
    have l := seq.length_eq
    simp only [List.length_cons] at l
    have lo := lowSub lx ly
    have z := bmul (le_refl w.totalDegree) lo
    rw [← mul_assoc]
    refine ih sd (by omega) ?_ (by omega) ?_
    · have v' := times zrow (x-y) ((Nat.add_le_add lo (bmul le_rfl (elDeg s 1))).trans (by omega))
      rw [elPerm seq,el1] at v'
      have u := times (minus hx hy) w
        ((Nat.add_le_add le_rfl ((totalDegree_sub ..).trans (max_le (hh lx) (hh ly)))).trans (by omega))
      convert minus v' u using 1;unfold H;ring
    · intro q pq;rw [mul_assoc];exact blk _ (.step seq pq)

theorem sixCriterion (st : Strip A 7 k 6 a g g') (ok : k%2=1) :
    PC3Refutable A 7 ↔ ∀ i, Block A 7 1 (cycle a g i) 5 := by
  constructor
  · intro ref i p pa
    obtain ⟨_,fp⟩ := exprPair (List.Subset.refl _) pa (fun _ => 0)
    have l := fp.deg (st.signs i)
    rw [mul_comm];exact times (show Dv A 7 1 from ref) p (by simp;omega)
  · intro hi
    have mid (i : ℕ) : Block A 7 1 (cycle a g i) 4 := by
      intro p pa
      exact descend (m:=5) (st.signs i) pa (by rw [cycle,List.length_cons,st.len])
        (st.rows ok i 1 (by decide) (by decide)) (by simp) (by decide) (hi i)
    apply st.short (j:=2) ok (by decide)
    intro i p pa
    exact descend (m:=7) (st.signs i) pa (by rw [cycle,List.length_cons,st.len])
      (st.rows ok i 1 (by decide) (by decide)) (by simp) (by decide) (mid i)

/-- Existence of a separating test on a product of FIVE disjoint differences
    is necessary and sufficient for the whole-graph lower bound. -/
theorem sixDual (st : Strip A 7 k 6 a g g') (ok : k%2=1) :
    (¬ PC3Refutable A 7) ↔
      ∃ (i : ℕ) (p : P V) (L : Test V), Pair (cycle a g i) 5 p ∧ Kills A 7 L ∧ L p = 1 := by
  constructor
  · intro nr
    by_contra h'
    apply nr
    apply (sixCriterion st ok).mpr
    intro i p pa
    rw [one_mul]
    by_contra no
    let E := space A 7
    obtain ⟨L,v,gp⟩ := LinearMap.exists_extend_of_notMem (K:=K) (V:=P V) (p:=E)
      (v:=p) (V':=K) (0 : E →ₗ[K] K) (show p ∉ E from no) 1
    exact h' ⟨i,p,L,pa,fun _ hp => DFunLike.congr_fun v ⟨_,hp⟩,gp⟩
  · rintro ⟨i,p,L,pa,kill,val⟩ ref
    have z := kill _ ((sixCriterion st ok).mp ref i p pa)
    rw [one_mul,val] at z
    exact one_ne_zero z

theorem target (k : ℕ) (hk : 3 ≤ k) (ok : k%2=1) :
    let A := color3System (genMycielski k 6)
    ∃ (a : ℕ → P (Fin (6*k+1))) (g g' : ℕ → Groups (Fin (6*k+1))),
      Strip A 7 k 6 a g g' ∧
      ((¬ PC3Refutable A 7) ↔ ∃ (i : ℕ) (p : P (Fin (6*k+1))) (L : Test (Fin (6*k+1))),
        Pair (cycle a g i) 5 p ∧ Kills A 7 L ∧ L p = 1) := by
  dsimp only
  obtain ⟨_,u,v⟩ := build k 5 7 hk (by decide)
  have t' := walkStrip u v
  exact ⟨_,_,_,t',sixDual t' ok⟩

#check descend
#print axioms descend
#check sixCriterion
#print axioms sixCriterion
#check sixDual
#print axioms sixDual
#check target
#print axioms target

end Sect211
end

