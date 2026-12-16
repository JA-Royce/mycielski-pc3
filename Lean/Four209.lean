import Column209
/-! All odd base cycles with four layers. -/
open MvPolynomial PEqualNP.ProofComplexity
noncomputable section
namespace Research209.Column
variable {V : Type} {G : SimpleGraph V}
set_option maxHeartbeats 1700000

lemma oddVanish {k : ℕ} (odd : k%2=1) (s : ℕ → P V)
    (wrap : ∀ i, s (i+k) = s i) (step : ∀ i, D G (s i+s (i+1))) :
    ∀ i, D G (s i) := by
  intro i
  have walk (n : ℕ) : D G (if n%2=0 then s i-s (i+n) else s i+s (i+n)) := by
    induction n with
    | zero => simpa using (PC3Derivable.zero (F:=color3System G) (B:=6))
    | succ n ih =>
      rw [← Nat.add_assoc]
      by_cases t : n%2=0
      · rw [ite_eq_right (by omega)]
        rw [ite_eq_left t] at ih
        rw [show s i + s (i+n+1) = (s i-s (i+n))+(s (i+n)+s (i+n+1)) by ring]
        exact ih.add (step (i+n))
      · rw [ite_eq_left (by omega)]
        rw [ite_eq_right t] at ih
        rw [show s i - s (i+n+1) = (s i+s (i+n))-(s (i+n)+s (i+n+1)) by ring]
        exact minus ih (step (i+n))
  have u := walk k
  rw [ite_eq_right (by omega), wrap] at u
  have w := u.add u
  rw [show s i+s i+(s i+s i) = s i by linear_combination s i * (three (V:=V))] at w
  exact w

/-- The graph can have identifications and extra edges. Only the listed adjacencies are used. -/
theorem fourWalk {k : ℕ} (odd : k%2=1) (o : V) (v : Fin 4 → ℕ → V)
    (wrap : ∀ t i, v t (i+k) = v t i)
    (base : ∀ i, G.Adj (v 0 i) (v 0 (i+1)))
    (up : ∀ t u : Fin 4, t.val + 1 = u.val → ∀ i, G.Adj (v t i) (v u (i+1)))
    (down : ∀ t u : Fin 4, t.val = u.val + 1 → ∀ i, G.Adj (v t i) (v u (i+1)))
    (top : ∀ i, G.Adj (v 3 i) o) : PC3Refutable (color3System G) 6 := by
  let p (t : Fin 4) (i : ℕ) : P V := X (v t i) - X o
  have low (t i) : Low (p t i) := subdeg .. 
  have edge (t u : Fin 4) (i : ℕ) (a : G.Adj (v t i) (v u (i+1))) :
      D G (H (p t i - p u (i+1))) := by
    unfold p H
    rw [sub_sub_sub_cancel_right]
    exact edgeD G a (by decide)
  have endEdge (i) : D G (H (p 3 i)) := edgeD G (top i) (by decide)
  have field (t i) : D G (F (p t i)) := diffD G _ _ (by decide)
  let j := fun i => J (p 0 i) (p 1 i) (p 2 i) (p 3 i)
  have eq (i) : D G (j i+j (i+1)) :=
    opp (low 0 i) (low 1 i) (low 2 i) (low 3 i)
      (low 0 (i+1)) (low 1 (i+1)) (low 2 (i+1)) (low 3 (i+1))
      (edge 0 0 i (base i)) (edge 0 1 i (up 0 1 rfl i)) (edge 1 0 i (down 1 0 rfl i))
      (edge 1 2 i (up 1 2 rfl i)) (edge 2 1 i (down 2 1 rfl i))
      (edge 2 3 i (up 2 3 rfl i)) (edge 3 2 i (down 3 2 rfl i))
      (endEdge i) (endEdge (i+1)) (field 3 i)
  have hj := oddVanish odd j (by intro i; simp only [j,p,wrap]) eq
  have nz (i) : D G (H (p 0 i)) :=
    force (low 0 i) (low 1 i) (low 2 i) (low 3 i) (field 0 i) (field 1 i) (endEdge i) (hj i)
  have vanish := oddVanish odd (p 0) (by intro i; simp only [p,wrap]) (fun i =>
    alt (low 0 i) (low 0 (i+1)) (nz i) (nz (i+1)) (edge 0 0 i (base i))) 0
  have sq := times vanish (p 0 0) ((Nat.add_le_add (low 0 0) (low 0 0)).trans (by decide))
  have h := minus sq (nz 0)
  rw [show p 0 0 * p 0 0 - H (p 0 0) = 1 by unfold H; ring] at h
  exact h

theorem gm4 (k : ℕ) (hk : 3 ≤ k) (odd : k%2=1) :
    PC3Refutable (color3System (genMycielski k 4)) 6 := by
  have pos : 0 < k := by omega
  have bound (t : Fin 4) (i : ℕ) : t.val*k+i%k < 4*k := by
    have a := Nat.mul_le_mul_right k (show t.val+1 ≤ 4 by omega)
    rw [Nat.add_mul,one_mul] at a
    have := Nat.mod_lt i pos; omega
  let v (t : Fin 4) (i : ℕ) : Fin (4*k+1) := ⟨t.val*k+i%k, Nat.lt_succ_of_lt (bound t i)⟩
  let o : Fin (4*k+1) := ⟨4*k,by omega⟩
  have div (t i) : (v t i).val/k = t.val := by
    dsimp [v]; rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt (Nat.mod_lt i pos),zero_add]
  have rem (t i) : (v t i).val%k = i%k := by simp [v]
  have cyc (i) : cycleAdj k (i%k) ((i+1)%k) := Or.inl (Nat.mod_add_mod ..)
  have next (i) : i%k ≠ (i+1)%k := by
    intro h
    have := Nat.mod_lt i pos
    have a : (i%k+1)%k=i%k := (Nat.mod_add_mod ..).trans h.symm
    by_cases q : i%k+1<k
    · rw [Nat.mod_eq_of_lt q] at a;omega
    · rw [show i%k+1=k by omega,Nat.mod_self] at a;omega
  have neq (t u i) : v t i ≠ v u (i+1) := by
    intro h
    exact next i ((rem t i).symm.trans ((congrArg (fun m => m.val%k) h).trans (rem u (i+1))))
  have cross (t u : Fin 4) (h : t.val+1=u.val ∨ u.val+1=t.val) (i) :
      (genMycielski k 4).Adj (v t i) (v u (i+1)) :=
    ⟨neq t u i, Or.inr (Or.inl ⟨bound t i,bound u (i+1),by rw [div,div]; exact h,
      by rw [rem,rem];exact cyc i⟩)⟩
  apply fourWalk odd o v
  · intro t i; simp [v]
  · intro i
    refine ⟨neq 0 0 i,Or.inl ?_⟩
    simpa [v] using And.intro (Nat.mod_lt i pos) (And.intro (Nat.mod_lt (i+1) pos) (cyc i))
  · exact fun t u h => cross t u (.inl h)
  · exact fun t u h => cross t u (.inr h.symm)
  · intro i
    have b : (v 3 i).val < 4*k := bound 3 i
    exact ⟨fun h => (ne_of_lt b) (congrArg Fin.val h),
      Or.inr (Or.inr (Or.inr ⟨rfl,b,by rw [div];rfl⟩))⟩

theorem gm94 : PC3Refutable (color3System (genMycielski 9 4)) 6 :=
  gm4 9 (by decide) (by decide)

end Research209.Column
end
