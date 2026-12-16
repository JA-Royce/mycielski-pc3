import Moments209
import Four209
import Winding208
import Pin209

open MvPolynomial PEqualNP.ProofComplexity
noncomputable section
namespace Research209

/-- There is no unconditional all-order extension theorem even in the
    four-layer family. This uses neither the large matrix nor a SAT solver. -/
theorem failsFourToSix (k : ℕ) (hk : 7 ≤ k) (odd : k%2=1) :
    let F := color3System (genMycielski k 4)
    ∃ L : Test (Fin (4*k+1)), Kills F 4 L ∧ L 1 = 1 ∧
      ¬ ∃ T : Test (Fin (4*k+1)), Kills F 6 T ∧ ∀ p, p.totalDegree ≤ 4 → T p = L p := by
  dsimp only
  obtain ⟨_,st,L,hL,norm⟩ := (stable_iff _ _).mp
    (Section208.layered k 4 hk odd (by decide)).2
  refine ⟨L,fun _ hp => stable_sound st hp L hL,norm,?_⟩
  rintro ⟨T,kill,agree⟩
  have q := kill 1 (Column.gm4 k (by omega) odd)
  rw [agree 1 (by simp),norm] at q
  exact one_ne_zero q

theorem collapse {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (φ : V → W) (pres : ∀ i j, G.Adj i j → H.Adj (φ i) (φ j))
    {d : ℕ} {p : P V} (h : PC3Derivable (color3System G) d p) :
    PC3Derivable (color3System H) d (rename φ p) := by
  induction h with
  | @ax p hp hd =>
    refine .ax ?_ ((totalDegree_rename_le φ p).trans hd)
    rcases hp with ⟨i,rfl⟩|⟨i,j,e,rfl⟩
    · exact Or.inl ⟨φ i, by rw [map_sub,map_pow,rename_X]⟩
    · exact Or.inr ⟨_,_,pres i j e, by simp only [map_sub,map_pow,rename_X,map_one]⟩
  | zero => rw [map_zero]; exact .zero
  | add _ _ h g => rw [map_add]; exact h.add g
  | smul c _ h => rw [map_smul]; exact h.smul c
  | @mulX i p _ hd ih =>
    have t := (totalDegree_rename_le φ (X i*p)).trans hd
    rw [map_mul,rename_X] at t ⊢
    exact ih.mulX _ t

/-- If a finite certificate rules out degree five, precoloring any adjacent
    pair cannot lower the minimum below five. -/
theorem pinned94
    (lower : ¬ PC3Refutable (color3System (genMycielski 9 4)) 5)
    (a b : Fin (4*9+1)) (α β : K) (e : (genMycielski 9 4).Adj a b) (ne : α ≠ β) :
    ¬ PC3Refutable (color3System (genMycielski 9 4) ∪ {X a-C α,X b-C β}) 4 :=
  fun h => lower (PEqualNP.Outside.L_pcx_762 _ _ a b α β 4 e ne h)
end Research209
end
