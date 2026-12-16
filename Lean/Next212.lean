import Results212
import Steps212

/-! Explicit target recurrence, a restriction on possible witnesses, and a
    numerical specialization of the conditional lifting step. -/
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211
noncomputable section
namespace Sect212
set_option maxHeartbeats 1500000

theorem gapUnique {r j t : ℕ} (h : Gap r j) (v : Gap r t) : j=t := by
  obtain ⟨n,a,_,b,c⟩ := h
  obtain ⟨m,x,_,y,z⟩ := v
  rcases lt_trichotomy n m with lt|eq|gt
  · have u := Nat.pow_le_pow_right (show 0 < 3 by decide) (show n+1 ≤ m by omega)
    rw [pow_succ] at u;omega
  · subst m;omega
  · have u := Nat.pow_le_pow_right (show 0 < 3 by decide) (show m+1 ≤ n by omega)
    rw [pow_succ] at u;omega

/-- The threshold is nondecreasing and moves by at most two. -/
theorem nextGap {r j : ℕ} (h : Gap r j) :
    let q := 2*r+1-2*j
    let b := 2*(r+1)+1-2*((r+1)/2)
    Gap (r+1) (if b < 3*q then j+1 else j+1-q) := by
  obtain ⟨n,a,u,b,c⟩ := h
  dsimp only
  split
  · exact ⟨n,by omega,by omega,by omega,by omega⟩
  · refine ⟨n+1,?_,?_,?_,?_⟩ <;> rw [pow_succ] <;> omega

theorem sevenGap : Gap 7 3 := by
  have m : Gap 6 5 := ⟨1,by decide,by decide,by decide,by decide⟩
  exact nextGap m

/-- If each summand identifies the ends of its omitted edge and kills each
    retained edge times p, then none can detect p in a valid full-graph sum. -/
theorem cutObstruction {V J : Type} [Fintype J] [DecidableEq J]
    {F : Set (P V)} {D : ℕ} (z : J → P V)
    (edges : ∀ i, Low (z i) ∧ Dv F D (H (z i)))
    (L : J → Test V) (valid : Kills F D (∑ i, L i))
    (p : P V) (bd : p.totalDegree+2 ≤ D)
    (cut : ∀ i j, L i (p*H (z j))=if i=j then -L i p else 0) :
    ∀ j, L j p=0 := by
  intro j
  have t := valid _ (times (edges j).2 p
    ((Nat.add_le_add (le_refl _) (hh (edges j).1)).trans bd))
  rw [LinearMap.sum_apply] at t
  simpa only [cut,Finset.sum_ite_eq',Finset.mem_univ,ite_true,neg_eq_zero] using t

theorem thirteenFlat
    (h : FlatStep (color3System (genMycielski 13 6)) 6)
    (n : ¬ PC3Refutable (color3System (genMycielski 13 6)) 6) :
    ¬ PC3Refutable (color3System (genMycielski 13 6)) 7 ∧
      PC3Refutable (color3System (genMycielski 13 6)) 8 :=
  ⟨flatLower h n,thirteenSix⟩

#check gapUnique
#print axioms gapUnique
#check nextGap
#print axioms nextGap
#check sevenGap
#print axioms sevenGap
#check cutObstruction
#print axioms cutObstruction
#check thirteenFlat
#print axioms thirteenFlat
end Sect212
end
