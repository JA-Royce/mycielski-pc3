import Quartic208

/-! Three-colour winding along an odd cycle cannot change across a shadow level.
    This is a purely combinatorial argument, separate from the PC3 lower bound. -/
open PEqualNP.ProofComplexity
namespace Winding208
abbrev K := ZMod 3
def step (x y : K) : ℤ := if x.val < y.val then 1 else -1
def total (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => total f n + f n

lemma opposite : ∀ x y : K, x ≠ y → step x y + step y x = 0 := by decide +kernel
lemma square : ∀ x y z w : K, x ≠ y → y ≠ z → x ≠ w → w ≠ z →
    step x y + step y z = step x w + step w z := by decide +kernel

lemma rot (f : ℕ → ℤ) (k : ℕ) (p : f k = f 0) :
    total (fun i => f (i+1)) k = total f k := by
  suffices h : ∀ n, total (fun i => f (i+1)) n + f 0 = total f n + f n by
    have := h k; omega
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [total];omega
lemma splitSum (f g : ℕ → ℤ) (k : ℕ) :
    total (fun i => f i + g i) k = total f k + total g k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [total,ih];omega

def W (k : ℕ) (f g : ℕ → K) : ℤ :=
  total (fun i => step (f i) (g (i+1))) k + total (fun i => step (g i) (f (i+1))) k
def compat (f g : ℕ → K) : Prop :=
  ∀ i, f i ≠ g (i+1) ∧ g i ≠ f (i+1)
def periodic (k : ℕ) (f : ℕ → K) : Prop := ∀ i, f (k+i) = f i

lemma repack {k : ℕ} {f g : ℕ → K} (p : periodic k f) (q : periodic k g) :
    W k f g = total (fun i => step (f i) (g (i+1)) + step (g (i+1)) (f (i+1+1))) k := by
  rw [splitSum (fun i => step (f i) (g (i+1))) (fun i => step (g (i+1)) (f (i+1+1)))]
  have h : step (g k) (f (k+1)) = step (g 0) (f (0+1)) := by
    rw [p 1,show g k = g 0 by simpa using q 0]
  exact congrArg (fun z => total (fun i => step (f i) (g (i+1))) k + z)
    (rot (fun i => step (g i) (f (i+1))) k h).symm

lemma transport {k : ℕ} {f g h : ℕ → K} (p : periodic k f) (q : periodic k g) (s : periodic k h)
    (a : compat g f) (b : compat f h) : W k g f = W k f h := by
  rw [show W k g f = W k f g by unfold W;omega,repack p q,repack p s]
  congr 2;funext i
  exact square _ _ _ _ (a i).2 (a (i+1)).1 (b i).1 (b (i+1)).2

lemma topZero {k : ℕ} {f : ℕ → K} (p : periodic k f) (z : K)
    (a : compat f (fun _ => z)) : W k f (fun _ => z) = 0 := by
  have h := rot (fun i => step z (f i)) k (by simpa using congrArg (step z) (p 0))
  unfold W
  rw [h,←splitSum]
  have e : (fun i => step (f i) z + step z (f i)) = (fun _ => (0 : ℤ)) := by
    funext i;exact opposite _ _ (a i).1
  rw [e]
  suffices t : ∀ n, total (fun _ => 0) n = 0 from t k
  intro n;induction n with
  | zero => rfl
  | succ n ih => simp [total,ih]

lemma bottom {k : ℕ} (odd : k%2=1) (f : ℕ → K) : W k f f ≠ 0 := by
  have par (n : ℕ) : total (fun i => step (f i) (f (i+1))) n % 2 = (n:ℤ)%2 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [total, Nat.cast_succ];unfold step at *; split <;> omega
  have := par k; unfold W; omega

lemma stack {r k : ℕ} (hr : 1 ≤ r) (odd : k%2=1) (f : ℕ → ℕ → K) (z : K)
    (p : ∀ t, periodic k (f t)) (a : compat (f 0) (f 0))
    (b : ∀ t, t < r → compat (f t) (f (t+1))) (last : f r = fun _ => z) : False := by
  have same (t : ℕ) (h : t<r) : W k (f 0) (f 0) = W k (f t) (f (t+1)) := by
    induction t with
    | zero => exact transport (p 0) (p 0) (p 1) a (b 0 h)
    | succ t ih =>
      exact (ih (by omega)).trans (transport (p _) (p _) (p _) (b t (by omega)) (b _ h))
  have h := same (r-1) (by omega)
  have h' := b (r-1) (by omega)
  rw [show r-1+1=r by omega,last] at h h'
  exact bottom odd (f 0) (h.trans (topZero (p _) z h'))

theorem uncolorable (k r : ℕ) (hk : 3 ≤ k) (odd : k%2=1) (hr : 1 ≤ r) :
    ¬∃ c : Fin (r*k+1) → ZMod 3, ∀ u v, (genMycielski k r).Adj u v → c u ≠ c v := by
  rintro ⟨c,hc⟩
  have pos : 0 < k := by omega
  have lim (t i : ℕ) (h : t<r) : t*k + i%k < r*k := by
    have a := Nat.mul_le_mul_right k (show t+1 ≤ r by omega)
    rw [Nat.succ_mul] at a;have := Nat.mod_lt i pos;omega
  let a : Fin (r*k+1) := ⟨r*k, by omega⟩
  let v : ℕ → ℕ → Fin (r*k+1) := fun t i =>
    if h : t < r then ⟨t*k + i%k, Nat.lt_succ_of_lt (lim t i h)⟩ else a
  have atv (t i : ℕ) (h : t<r) : (v t i).val = t*k+i%k := by simp [v,h]
  have div (t i : ℕ) (h : t<r) : (v t i).val / k = t := by
    rw [atv t i h,Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt (Nat.mod_lt i pos),Nat.zero_add]
  have md (t i : ℕ) (h : t<r) : (v t i).val % k = i%k := by simp [atv t i h]
  have cyc (i : ℕ) : cycleAdj k (i%k) ((i+1)%k) := Or.inl (Nat.mod_add_mod ..)
  have link (t : ℕ) (ht : t < r) (i j : ℕ) (s : cycleAdj k (i%k) (j%k)) :
      (genMycielski k r).Adj (v t i) (v (t+1) j) := by
    have l : (v t i).val < r*k := by rw [atv t i ht];exact lim t i ht
    by_cases ht' : t+1<r
    · have m : (v (t+1) j).val < r*k := by rw [atv _ _ ht'];exact lim _ _ ht'
      refine ⟨?_,Or.inr (Or.inl ⟨l,m,Or.inl ?_,?_⟩)⟩
      · intro e;have := div t i ht;rw [e,div _ _ ht'] at this;omega
      · rw [div _ _ ht,div _ _ ht']
      · rw [md _ _ ht,md _ _ ht'];exact s
    · have eq : (v (t+1) j).val = r*k := by simp [v,ht',a]
      exact ⟨by intro e;rw [e,eq] at l;omega,Or.inr (Or.inr (Or.inr ⟨eq,l,by rw [div _ _ ht];omega⟩))⟩
  apply stack (k:=k) hr odd (fun t i => c (v t i)) (c a)
  · intro t i;apply congrArg c;apply Fin.ext
    by_cases h : t<r
    · rw [atv t _ h,atv t _ h];simp
    · simp [v,h]
  · intro i
    have le (i : ℕ) : (v 0 i).val = i%k := by rw [atv _ _ hr];simp
    have edge : (genMycielski k r).Adj (v 0 i) (v 0 (i+1)) := by
      refine ⟨?_,Or.inl ⟨by rw [le];exact Nat.mod_lt _ pos,by rw [le];exact Nat.mod_lt _ pos,
        by rw [le,le];exact cyc i⟩⟩
      intro e
      have eq := congrArg Fin.val e
      rw [le,le] at eq
      have hi := Nat.mod_lt i pos
      have aux : (i%k + 1) % k = i % k := (Nat.mod_add_mod ..).trans eq.symm
      by_cases h : i%k+1 < k
      · rw [Nat.mod_eq_of_lt h] at aux;omega
      · rw [show i%k+1=k by omega,Nat.mod_self] at aux;omega
    exact ⟨hc _ _ edge,hc _ _ edge⟩
  · intro t ht i
    exact ⟨hc _ _ (link t ht i _ (cyc i)),hc _ _ (link t ht _ i (Or.symm (cyc i))).symm⟩
  · funext i;simp [v]
end Winding208

theorem PEqualNP.Outside.L_pcx_756 :
    ∀ r : ℕ, 1 ≤ r → ¬ ∃ c : Fin (r * (2 * r + 1) + 1) → ZMod 3, ∀ u v,
    (genMycielski (2 * r + 1) r).Adj u v → c u ≠ c v :=
  fun r hr => Winding208.uncolorable _ _ (by omega) (by omega) hr

#print axioms PEqualNP.Outside.L_pcx_756

namespace Winding208

lemma cycleStep {k i j : ℕ} (_hk : 0<k) (hi : i<k) (hj : j<k) (e : cycleAdj k i j) :
    ∃ z : ℤ, (i:ℤ) - j + k*z = 1 ∨ (i:ℤ) - j + k*z = -1 := by
  rcases e with a|a
  · by_cases h : i+1 < k
    · rw [Nat.mod_eq_of_lt h] at a;exact ⟨0,Or.inr (by rw [mul_zero];omega)⟩
    · rw [show i+1=k by omega, Nat.mod_self] at a
      exact ⟨-1,Or.inr (by rw [mul_neg_one];omega)⟩
  · by_cases h : j+1 < k
    · rw [Nat.mod_eq_of_lt h] at a;exact ⟨0,Or.inl (by rw [mul_zero];omega)⟩
    · rw [show j+1=k by omega, Nat.mod_self] at a
      exact ⟨1,Or.inl (by rw [mul_one];omega)⟩

lemma noCycle5 {k a b c d e : ℕ} (hk : 7≤k) (ha : a<k) (hb : b<k)
    (hc : c<k) (hd : d<k) (he : e<k) (ab : cycleAdj k a b) (bc : cycleAdj k b c)
    (cd : cycleAdj k c d) (de : cycleAdj k d e) (ea : cycleAdj k e a) : False := by
  have pos : 0 < k := by omega
  obtain ⟨p,hp⟩ := cycleStep pos ha hb ab
  obtain ⟨q,hq⟩ := cycleStep pos hb hc bc
  obtain ⟨s,hs⟩ := cycleStep pos hc hd cd
  obtain ⟨t,ht⟩ := cycleStep pos hd he de
  obtain ⟨u,hu⟩ := cycleStep pos he ha ea
  let z := p+q+s+t+u
  have eq : (k:ℤ)*z = k*p+k*q+k*s+k*t+k*u := by unfold z;ring
  have big : (k:ℤ)*z ≤ -(k:ℤ) ∨ (k:ℤ)*z=0 ∨ (k:ℤ) ≤ (k:ℤ)*z := by
    rcases lt_trichotomy z 0 with l|l|l
    · left;simpa using mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) (show (0:ℤ) ≤ k by omega)
    · right;left;rw [l,mul_zero]
    · right;right;simpa using mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) (show (0:ℤ) ≤ k by omega)
  omega

lemma height {k r : ℕ} (hk : 0<k) {i j : Fin (r*k+1)} (e : (genMycielski k r).Adj i j) :
    i.val/k + 1 = j.val/k ∨ j.val/k + 1 = i.val/k ∨ (i.val/k = 0 ∧ j.val/k = 0) := by
  rcases e.2 with ⟨a,b,_⟩|⟨_,_,p,_⟩|⟨a,_,q⟩|⟨a,_,q⟩
  · exact Or.inr (Or.inr ⟨Nat.div_eq_of_lt a,Nat.div_eq_of_lt b⟩)
  · exact p.imp_right Or.inl
  · right;left;rw [a,Nat.mul_div_cancel _ hk,q]
  · left;rw [a,Nat.mul_div_cancel _ hk,q]

lemma project {k r : ℕ} {i j : Fin (r*k+1)} (e : (genMycielski k r).Adj i j)
    (a : i.val ≠ r*k) (b : j.val ≠ r*k) : cycleAdj k (i.val%k) (j.val%k) := by
  rcases e.2 with ⟨x,y,p⟩|⟨_,_,_,p⟩|⟨x,_⟩|⟨y,_⟩
  · rw [Nat.mod_eq_of_lt x,Nat.mod_eq_of_lt y];exact p
  · exact p
  · exact (a x).elim
  · exact (b y).elim

set_option maxHeartbeats 2000000 in
lemma noFive {k r : ℕ} (hk : 7 ≤ k) (hr : 3 ≤ r) (a b c d e : Fin (r*k+1))
    (ab : (genMycielski k r).Adj a b) (bc : (genMycielski k r).Adj b c)
    (cd : (genMycielski k r).Adj c d) (de : (genMycielski k r).Adj d e) :
    ¬(genMycielski k r).Adj e a := by
  intro ea
  have pos : 0<k := by omega
  by_cases apex : a.val=r*k ∨ b.val=r*k ∨ c.val=r*k ∨ d.val=r*k ∨ e.val=r*k
  · have H : a.val/k=r ∨ b.val/k=r ∨ c.val/k=r ∨ d.val/k=r ∨ e.val/k=r := by
      rcases apex with p|p|p|p|p <;> simp [p,Nat.mul_div_cancel _ pos]
    clear apex
    have u := height pos ab
    have v := height pos bc
    have w := height pos cd
    have x := height pos de
    have y := height pos ea
    omega
  simp only [not_or] at apex
  obtain ⟨ha,hb,hc,hd,he⟩ := apex
  exact noCycle5 hk (Nat.mod_lt _ pos) (Nat.mod_lt _ pos) (Nat.mod_lt _ pos) (Nat.mod_lt _ pos)
    (Nat.mod_lt _ pos) (project ab ha hb) (project bc hb hc) (project cd hc hd)
    (project de hd he) (project ea he ha)
end Winding208
open PEqualNP.ProofComplexity

/-- An infinite family which is not three-colourable and cannot be refuted
    at unreduced degree at most four in the specified PC3 calculus. -/
theorem Section208.layered (k r : ℕ) (hk : 7 ≤ k) (ho : k%2=1) (hr : 3 ≤ r) :
    (¬ ∃ c : Fin (r*k+1) → ZMod 3, ∀ u v, (genMycielski k r).Adj u v → c u ≠ c v) ∧
    ¬ PC3Refutable (color3System (genMycielski k r)) 4 := by
  refine ⟨Winding208.uncolorable _ _ (by omega) ho (by omega),Quartic208.noDegreeFour ?_⟩
  refine ⟨?_, Winding208.noFive hk hr⟩
  intro i j l a b c
  exact Winding208.noFive hk hr i j i j l a a.symm a b c.symm

theorem PEqualNP.Outside.L_pcx_753 :
    (¬ ∃ c : Fin 22 → ZMod 3, ∀ u v, (genMycielski 7 3).Adj u v → c u ≠ c v) ∧
    ¬ PC3Refutable (color3System (genMycielski 7 3)) 4 :=
  Section208.layered 7 3 (by decide) (by decide) (by decide)

#print axioms Section208.layered
#print axioms PEqualNP.Outside.L_pcx_753
