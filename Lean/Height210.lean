import Lift210
open MvPolynomial PEqualNP.ProofComplexity Research209
namespace Sect210
set_option maxHeartbeats 1200000
lemma nextDistinct {k : ℕ} (hk : 3 ≤ k) {i : ℕ} (hi : i<k) : (i+1)%k ≠ i := by
  by_cases h : i+1<k
  · rw [Nat.mod_eq_of_lt h];omega
  · rw [show i+1=k by omega,Nat.mod_self];omega

/-- Any number of lowest levels may be collapsed to the ground cycle. -/
theorem heightMap (k r s : ℕ) (hk : 3 ≤ k) (hs : 1 ≤ s) (hr : s ≤ r) :
    ∃ φ : Fin (r*k+1) → Fin (s*k+1), ∀ u v, (genMycielski k r).Adj u v →
      (genMycielski k s).Adj (φ u) (φ v) := by
  have pos : 0 < k := by omega
  let ht (u : Fin (r*k+1)) := u.val/k+s-r
  have hb (u : Fin (r*k+1)) (h : u.val<r*k) : ht u < s := by
    have := (Nat.div_lt_iff_lt_mul pos).mpr h
    unfold ht; omega
  have lim (u : Fin (r*k+1)) (h : u.val<r*k) : ht u*k+u.val%k < s*k := by
    have a := Nat.mul_le_mul_right k (hb u h)
    rw [Nat.succ_mul] at a
    have := Nat.mod_lt u.val pos;omega
  let num (u : Fin (r*k+1)) := if u.val<r*k then ht u*k+u.val%k else s*k
  let φ (u : Fin (r*k+1)) : Fin (s*k+1) := ⟨num u, by
    unfold num;split
    · rename_i p;exact Nat.lt_succ_of_lt (lim u p)
    · exact Nat.lt_succ_self _⟩
  have bot (u : Fin (r*k+1)) (h : u.val < r*k) : (φ u).val < s*k ∧ (φ u).val/k = ht u ∧
      (φ u).val%k = u.val%k := by
    change num u < s*k ∧ num u/k = ht u ∧ num u%k = u.val%k
    rw [show num u = ht u*k+u.val%k from ite_eq_left h]
    refine ⟨lim u h,?_,by simp⟩
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt (Nat.mod_lt _ pos),zero_add]
  have ap (u : Fin (r*k+1)) (h : u.val=r*k) : (φ u).val=s*k := by
    change num u = s*k;unfold num;rw [h,ite_eq_right (by omega)]
  have grid (u v : Fin (r*k+1)) (hu : u.val<r*k) (hv : v.val<r*k)
      (c : cycleAdj k (u.val%k) (v.val%k))
      (pair : (ht u = 0 ∧ ht v = 0) ∨ ht u+1 = ht v ∨ ht v+1 = ht u) :
      (genMycielski k s).Adj (φ u) (φ v) := by
    obtain ⟨p,q,w⟩ := bot u hu
    obtain ⟨x,y,z⟩ := bot v hv
    rw [← w,← z] at c
    refine ⟨?_,?_⟩
    · intro eq; rw [eq] at c
      exact c.elim (nextDistinct hk (Nat.mod_lt _ pos)) (nextDistinct hk (Nat.mod_lt _ pos))
    rcases pair with h|h
    · have m := (Nat.div_lt_iff_lt_mul pos).mp (show (φ u).val/k<1 by omega)
      have n := (Nat.div_lt_iff_lt_mul pos).mp (show (φ v).val/k<1 by omega)
      rw [one_mul] at m n
      rw [Nat.mod_eq_of_lt m,Nat.mod_eq_of_lt n] at c
      exact Or.inl ⟨m,n,c⟩
    · exact Or.inr (Or.inl ⟨p,x,by rw [q,y];exact h,c⟩)
  have spoke (u v : Fin (r*k+1)) (h : u.val=r*k) (v1 : v.val<r*k)
      (v2 : v.val/k+1=r) : (genMycielski k s).Adj (φ u) (φ v) := by
    have a := ap u h
    obtain ⟨b,c,_⟩ := bot v v1
    refine ⟨fun h => (ne_of_lt b) ((congrArg Fin.val h).symm.trans a),
      Or.inr (Or.inr (Or.inl ⟨a,b,?_⟩))⟩
    rw [c];unfold ht;omega
  refine ⟨φ,?_⟩
  rintro u v ⟨_,h⟩
  rcases h with ⟨p,q,t⟩|⟨p,q,w,t⟩|⟨p,q,t⟩|⟨p,q,t⟩
  · have a := Nat.mul_le_mul_right k (show 1≤r by omega)
    rw [one_mul] at a
    apply grid u v (by omega) (by omega)
    · rw [Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt q];exact t
    · unfold ht;rw [Nat.div_eq_of_lt p,Nat.div_eq_of_lt q];omega
  · exact grid u v p q t (by unfold ht;omega)
  · exact spoke u v p q t
  · exact (spoke v u p q t).symm

theorem heightMono (k r s d : ℕ) (hk : 3 ≤ k) (hs : 1 ≤ s) (hr : s ≤ r)
    (ref : PC3Refutable (color3System (genMycielski k r)) d) :
    PC3Refutable (color3System (genMycielski k s)) d := by
  obtain ⟨φ,e⟩ := heightMap k r s hk hs hr
  have m := collapse _ _ φ e ref
  rwa [map_one] at m

def budget : ℕ → ℕ
  | 0 => 1
  | r+1 => budget r+4

theorem budgetFormula (r : ℕ) : budget r = 4*r+1 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [budget,ih]; omega

theorem recursiveUpper (k r : ℕ) (hk : 3 ≤ k) (odd : k%2=1) (hr : 1 ≤ r) :
    PC3Refutable (color3System (genMycielski k r)) (budget r) := by
  rw [budgetFormula];exact allLayers _ _ hk odd hr
end Sect210
