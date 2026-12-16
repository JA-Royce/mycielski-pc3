import Bridge209
open MvPolynomial PEqualNP.ProofComplexity
namespace Research209
private def col (i : ℕ) := if i < 9 then i else (i-9)%2
private lemma cb (i : ℕ) : col i < 9 := by unfold col; split <;> omega
private lemma step9 {k i : ℕ} (hk : 9 ≤ k) (odd : k%2=1) (hi : i<k) :
    cycleAdj 9 (col i) (col ((i+1)%k)) := by
  by_cases h : i+1<k
  · rw [Nat.mod_eq_of_lt h]
    unfold cycleAdj col
    split_ifs <;> omega
  · rw [show i+1=k by omega,Nat.mod_self]
    by_cases small : i < 9
    · rw [show i = 8 by omega]; exact Or.inl (by decide)
    · unfold cycleAdj col; split_ifs <;> omega

private lemma fold9 {k i j : ℕ} (hk : 9 ≤ k) (odd : k%2=1) (hi : i<k) (hj : j<k)
    (e : cycleAdj k i j) : cycleAdj 9 (col i) (col j) := by
  rcases e with h|h
  · rw [← h];exact step9 hk odd hi
  · rw [← h];exact Or.symm (step9 hk odd hj)

set_option maxHeartbeats 1500000
theorem map94 (k r : ℕ) (hk : 9 ≤ k) (odd : k%2=1) (hr : 4 ≤ r) :
    ∃ φ : Fin (r*k+1) → Fin (4*9+1), ∀ u v, (genMycielski k r).Adj u v →
       (genMycielski 9 4).Adj (φ u) (φ v) := by
  have pos : 0 < k := by omega
  let ht (u : Fin (r*k+1)) := u.val/k+4-r
  have hb (u : Fin (r*k+1)) (h : u.val<r*k) : ht u < 4 := by
    have := (Nat.div_lt_iff_lt_mul pos).mpr h
    unfold ht; omega
  let num (u : Fin (r*k+1)) := if u.val < r*k then 9*ht u+col (u.val%k) else 36
  let φ (u : Fin (r*k+1)) : Fin (4*9+1) := ⟨num u, by
    unfold num
    split
    · rename_i p; have := hb u p;have := cb (u.val%k); omega
    · decide⟩
  have bot (u : Fin (r*k+1)) (h : u.val < r*k) : (φ u).val < 36 ∧ (φ u).val/9 = ht u ∧
      (φ u).val%9 = col (u.val%k) := by
    change num u < 36 ∧ num u/9 = ht u ∧ num u%9 = col (u.val%k)
    rw [show num u = 9*ht u+col (u.val%k) from ite_eq_left h]
    have := hb u h;have := cb (u.val%k);omega
  have ap (u : Fin (r*k+1)) (h : u.val=r*k) : (φ u).val=36 := by
    change num u = 36;unfold num;rw [h,ite_eq_right (by omega)]
  have grid (u v : Fin (r*k+1)) (hu : u.val<r*k) (hv : v.val<r*k)
      (c : cycleAdj k (u.val%k) (v.val%k))
      (pair : (ht u = 0 ∧ ht v = 0) ∨ ht u+1 = ht v ∨ ht v+1 = ht u) :
      (genMycielski 9 4).Adj (φ u) (φ v) := by
    obtain ⟨p,q,s⟩ := bot u hu
    obtain ⟨x,y,z⟩ := bot v hv
    have a := fold9 hk odd (Nat.mod_lt _ pos) (Nat.mod_lt _ pos) c
    rw [← s,← z] at a
    refine ⟨?_,?_⟩
    · intro eq; rw [eq] at a; unfold cycleAdj at a; omega
    rcases pair with h|h
    · have m : (φ u).val < 9 := by omega
      have n : (φ v).val < 9 := by omega
      rw [Nat.mod_eq_of_lt m,Nat.mod_eq_of_lt n] at a
      exact Or.inl ⟨m,n,a⟩
    · exact Or.inr (Or.inl ⟨p,x,by rw [q,y];exact h,a⟩)
  have spoke (u v : Fin (r*k+1)) (h : u.val=r*k) (v1 : v.val<r*k)
      (v2 : v.val/k+1=r) : (genMycielski 9 4).Adj (φ u) (φ v) := by
    have a := ap u h
    obtain ⟨b,c,_⟩ := bot v v1
    refine ⟨fun h => (ne_of_lt b) ((congrArg Fin.val h).symm.trans a),
      Or.inr (Or.inr (Or.inl ⟨a,b,?_⟩))⟩
    rw [c];unfold ht;omega
  refine ⟨φ,?_⟩
  rintro u v ⟨_,h⟩
  rcases h with ⟨p,q,t⟩|⟨p,q,s,t⟩|⟨p,q,t⟩|⟨p,q,t⟩
  · have a := Nat.mul_le_mul_right k (show 1≤r by omega)
    rw [one_mul] at a
    apply grid u v (by omega) (by omega)
    · rw [Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt q];exact t
    · unfold ht;rw [Nat.div_eq_of_lt p,Nat.div_eq_of_lt q];omega
  · exact grid u v p q t (by unfold ht;omega)
  · exact spoke u v p q t
  · exact (spoke v u p q t).symm

/-- The only input left to a finite external checker is named explicitly. -/
theorem six_family (lower : ¬ PC3Refutable (color3System (genMycielski 9 4)) 5)
    (k r : ℕ) (hk : 9 ≤ k) (odd : k%2=1) (hr : 4 ≤ r) :
    ¬ PC3Refutable (color3System (genMycielski k r)) 5 := by
  obtain ⟨φ,h⟩ := map94 k r hk odd hr
  intro ref
  have m := collapse _ _ φ h ref
  rw [map_one] at m
  exact lower m

theorem exactFour (lower : ¬ PC3Refutable (color3System (genMycielski 9 4)) 5)
    (k : ℕ) (hk : 9 ≤ k) (odd : k%2=1) :
    PC3Refutable (color3System (genMycielski k 4)) 6 ∧
    ¬ PC3Refutable (color3System (genMycielski k 4)) 5 :=
  ⟨Column.gm4 _ (by omega) odd, six_family lower k 4 hk odd (by decide)⟩
end Research209
