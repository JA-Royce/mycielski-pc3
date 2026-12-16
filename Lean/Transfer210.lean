import Transfer209
import Criterion210
import Layers210
open MvPolynomial PEqualNP.ProofComplexity
open Research209
namespace Sect210
private def col (i : ℕ) := if i < 11 then i else (i-11)%2
private lemma cb (i : ℕ) : col i < 11 := by unfold col; split <;> omega
private lemma step11 {k i : ℕ} (hk : 11 ≤ k) (odd : k%2=1) (hi : i<k) :
    cycleAdj 11 (col i) (col ((i+1)%k)) := by
  by_cases h : i+1<k
  · rw [Nat.mod_eq_of_lt h]
    unfold cycleAdj col
    split_ifs <;> omega
  · rw [show i+1=k by omega,Nat.mod_self]
    by_cases small : i < 11
    · rw [show i = 10 by omega]; exact Or.inl (by decide)
    · unfold cycleAdj col; split_ifs <;> omega

private lemma fold11 {k i j : ℕ} (hk : 11 ≤ k) (odd : k%2=1) (hi : i<k) (hj : j<k)
    (e : cycleAdj k i j) : cycleAdj 11 (col i) (col j) := by
  rcases e with h|h
  · rw [← h];exact step11 hk odd hi
  · rw [← h];exact Or.symm (step11 hk odd hj)

set_option maxHeartbeats 1500000
theorem map115 (k r : ℕ) (hk : 11 ≤ k) (odd : k%2=1) (hr : 5 ≤ r) :
    ∃ φ : Fin (r*k+1) → Fin (5*11+1), ∀ u v, (genMycielski k r).Adj u v →
       (genMycielski 11 5).Adj (φ u) (φ v) := by
  have pos : 0 < k := by omega
  let ht (u : Fin (r*k+1)) := u.val/k+5-r
  have hb (u : Fin (r*k+1)) (h : u.val<r*k) : ht u < 5 := by
    have := (Nat.div_lt_iff_lt_mul pos).mpr h
    unfold ht; omega
  let num (u : Fin (r*k+1)) := if u.val < r*k then 11*ht u+col (u.val%k) else 55
  let φ (u : Fin (r*k+1)) : Fin (5*11+1) := ⟨num u, by
    unfold num
    split
    · rename_i p; have := hb u p;have := cb (u.val%k); omega
    · decide⟩
  have bot (u : Fin (r*k+1)) (h : u.val < r*k) : (φ u).val < 55 ∧ (φ u).val/11 = ht u ∧
      (φ u).val%11 = col (u.val%k) := by
    change num u < 55 ∧ num u/11 = ht u ∧ num u%11 = col (u.val%k)
    rw [show num u = 11*ht u+col (u.val%k) from ite_eq_left h]
    have := hb u h;have := cb (u.val%k);omega
  have ap (u : Fin (r*k+1)) (h : u.val=r*k) : (φ u).val=55 := by
    change num u = 55;unfold num;rw [h,ite_eq_right (by omega)]
  have grid (u v : Fin (r*k+1)) (hu : u.val<r*k) (hv : v.val<r*k)
      (c : cycleAdj k (u.val%k) (v.val%k))
      (pair : (ht u = 0 ∧ ht v = 0) ∨ ht u+1 = ht v ∨ ht v+1 = ht u) :
      (genMycielski 11 5).Adj (φ u) (φ v) := by
    obtain ⟨p,q,s⟩ := bot u hu
    obtain ⟨x,y,z⟩ := bot v hv
    have a := fold11 hk odd (Nat.mod_lt _ pos) (Nat.mod_lt _ pos) c
    rw [← s,← z] at a
    refine ⟨?_,?_⟩
    · intro eq; rw [eq] at a; unfold cycleAdj at a; omega
    rcases pair with h|h
    · have m : (φ u).val < 11 := by omega
      have n : (φ v).val < 11 := by omega
      rw [Nat.mod_eq_of_lt m,Nat.mod_eq_of_lt n] at a
      exact Or.inl ⟨m,n,a⟩
    · exact Or.inr (Or.inl ⟨p,x,by rw [q,y];exact h,a⟩)
  have spoke (u v : Fin (r*k+1)) (h : u.val=r*k) (v1 : v.val<r*k)
      (v2 : v.val/k+1=r) : (genMycielski 11 5).Adj (φ u) (φ v) := by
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


/-- Finite check at (11,5), followed by a homomorphism for every longer odd
    cycle and every higher layer count. -/
theorem sevenFamily (c : Certificate pinned115 6)
    (k r : ℕ) (hk : 11 ≤ k) (odd : k%2=1) (hr : 5 ≤ r) :
    ¬ PC3Refutable (color3System (genMycielski k r)) 6 := by
  obtain ⟨φ,e⟩ := map115 k r hk odd hr
  intro h
  have m := collapse _ _ φ e h
  rw [map_one] at m
  exact fromCertificate c m

theorem exactFive (c : Certificate pinned115 6)
    (k : ℕ) (hk : 11 ≤ k) (odd : k%2=1) :
    PC3Refutable (color3System (genMycielski k 5)) 7 ∧
    ¬PC3Refutable (color3System (genMycielski k 5)) 6 :=
  ⟨gm5 k (by omega) odd, sevenFamily c k 5 hk odd (by decide)⟩

theorem exactNine (low : ¬PC3Refutable (color3System (genMycielski 9 4)) 5)
    (high : PC3Refutable (color3System (genMycielski 9 5)) 6) :
    PC3Refutable (color3System (genMycielski 9 5)) 6 ∧
    ¬ PC3Refutable (color3System (genMycielski 9 5)) 5 :=
  ⟨high,six_family low 9 5 (by decide) (by decide) (by decide)⟩

def Barrier {V : Type} (A : Set (P V)) (d D : ℕ) :=
  (∃ L, Normal A d L) ∧ (∀ L, Normal A d L → ¬Extends A d D L)

theorem barrier {V : Type} {A : Set (P V)} {d D : ℕ}
    (low : ¬PC3Refutable A d) (high : PC3Refutable A D) : Barrier A d D := by
  refine ⟨normalIff.mpr low,?_⟩
  rintro L n ⟨T,h,g⟩
  have a := h 1 high
  rw [g _ (by simp),n.2] at a
  exact one_ne_zero a

theorem fiveToSeven (low : ¬PC3Refutable (color3System (genMycielski 9 4)) 5)
    (k : ℕ) (hk : 9 ≤ k) (odd : k%2=1) : Barrier (color3System (genMycielski k 5)) 5 7 :=
  barrier (six_family low k 5 hk odd (by decide)) (gm5 k (by omega) odd)

theorem sixToSeven (c : Certificate pinned115 6)
    (k : ℕ) (hk : 11 ≤ k) (odd : k%2=1) : Barrier (color3System (genMycielski k 5)) 6 7 :=
  barrier (exactFive c k hk odd).2 (exactFive c k hk odd).1

theorem allBarriers (c : Certificate pinned115 6)
    (k r : ℕ) (hk : 11 ≤ k) (odd : k%2=1) (hr : 5 ≤ r) :
    Barrier (color3System (genMycielski k r)) 6 (4*r+1) :=
  barrier (sevenFamily c k r hk odd hr) (allLayers k r (by omega) odd (by omega))

theorem fromFour (k r : ℕ) (hk : 7 ≤ k) (odd : k%2=1) (hr : 3 ≤ r) :
    Barrier (color3System (genMycielski k r)) 4 (4*r+1) :=
  barrier (Section208.layered k r hk odd hr).2 (allLayers k r (by omega) odd (by omega))
end Sect210
