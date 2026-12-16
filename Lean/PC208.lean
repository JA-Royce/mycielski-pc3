/-
Section 208 • strict polynomial calculus over ZMod 3.
The definitions below are imported unchanged from open-goat/pequalnp-proofs.
Reference revision 4db4bf951404b36631eab8311508cfb712268273.
-/
import PEqualNP.Defs.ProofComplexityPC3
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
Degree-four polynomial calculus for the one-shadow Mycielski construction.
The apex is kept as an indeterminate throughout. No field reduction takes
place inside a multiplication step.
-/
open MvPolynomial
open PEqualNP.ProofComplexity
noncomputable section
namespace Section208

variable {V : Type}
private abbrev P (V : Type) := MvPolynomial V (ZMod 3)
private abbrev D (G : SimpleGraph V) := PC3Derivable (color3System G) 4
private def d (i a : V) : P V := X i - X a
private def F (x : P V) := x ^ 3 - x
private def H (x : P V) := x ^ 2 - 1
private def S (x p : P V) := x + (1 - x^2) * p
private def R (x q : P V) := x^2 + x*q

private lemma charThree : (3 : P V) = 0 := by
  simpa only [map_ofNat, map_zero] using congrArg (C : ZMod 3 →+* P V) (show (3 : ZMod 3) = 0 by decide)

variable {G : SimpleGraph V} {f g : P V}

private lemma subD (hf : D G f) (hg : D G g) : D G (f-g) := by
  simpa [sub_eq_add_neg] using hf.add (hg.smul (-1))

private lemma degD (i a : V) : (d i a).totalDegree ≤ 1 := by
  exact (totalDegree_sub ..).trans (by simp)

private lemma degH (h : f.totalDegree ≤ 1) : (H f).totalDegree ≤ 2 :=
  (totalDegree_sub ..).trans (max_le ((totalDegree_pow ..).trans (by omega)) (by simp))

private lemma degF (h : f.totalDegree ≤ 1) : (F f).totalDegree ≤ 3 :=
  (totalDegree_sub ..).trans (max_le ((totalDegree_pow ..).trans (by omega)) (by omega))

private lemma degR (hf : f.totalDegree ≤ 1) (hg : g.totalDegree ≤ 1) :
    (R f g).totalDegree ≤ 2 :=
  (totalDegree_add ..).trans (max_le ((totalDegree_pow ..).trans (by omega))
    ((totalDegree_mul ..).trans (by omega)))

private lemma degS (hf : f.totalDegree ≤ 1) (hg : g.totalDegree ≤ 1) :
    (S f g).totalDegree ≤ 3 := by
  have h1 : (1 - f^2).totalDegree ≤ 2 :=
    (totalDegree_sub ..).trans (max_le (by simp) ((totalDegree_pow ..).trans (by omega)))
  exact (totalDegree_add ..).trans (max_le (by omega) ((totalDegree_mul ..).trans (by omega)))

/-- Each centered multiplication consists of two legal variable multiplications. -/
private lemma mult (i a : V) (hf : D G f) (bound : f.totalDegree ≤ 3) :
    D G (d i a * f) := by
  have ok (j : V) : ((X j : P V)*f).totalDegree ≤ 4 :=
    (totalDegree_mul ..).trans (by rw [totalDegree_X]; omega)
  rw [d, sub_mul]
  exact subD (hf.mulX i (ok i)) (hf.mulX a (ok a))

private lemma edge {u v : V} (huv : G.Adj u v) : D G (H (d u v)) :=
  .ax (Or.inr ⟨u,v,huv,rfl⟩) ((degH (degD ..)).trans (by decide))

private lemma fieldD (G : SimpleGraph V) (i a : V) : D G (F (d i a)) := by
  have base (j : V) : D G (F (X j)) :=
    .ax (Or.inl ⟨j,rfl⟩) ((degF (by simp)).trans (by decide))
  have he : F (d i a) = F (X i : P V) - F (X a) := by
    unfold F d
    linear_combination (-X i * X a * (X i - X a)) * (charThree (V:=V))
  rw [he]
  exact subD (base i) (base a)

private lemma cross {i b a : V} (hib : G.Adj i b) (hba : G.Adj b a) :
    D G (R (d i a) (d b a)) := by
  have he : R (d i a) (d b a) = H (d i b) - H (d b a) := by
    unfold R H d
    linear_combination ((X i-X a) * (X b-X a)) * (charThree (V:=V))
  rw [he]
  exact subD (edge hib) (edge hba)

/-- Local identity for the two selectors. This is a polynomial identity in characteristic three. -/
private lemma selectorIdentity (x y p q : P V) :
    S x p + S y q =
      (x*H (x-y) + y*H (x-y) - p*H (x-y) - q*H (x-y)) +
      (q*R x q + y*R x q) + (p*R y p + x*R y p)
      - x*H q - y*H p - F x - F y := by
  unfold S R H F
  linear_combination (-x*y*(p+q)) * (charThree (V:=V))

private lemma opposite {i j b c a : V} (ij : G.Adj i j)
    (ic : G.Adj i c) (jb : G.Adj j b) (ba : G.Adj b a) (ca : G.Adj c a) :
    D G (S (d i a) (d b a) + S (d j a) (d c a)) := by
  have diff : d i a - d j a = d i j := by unfold d; ring
  have e := edge ij
  have r := cross ic ca
  have s := cross jb ba
  have e' := (degH (degD i j)).trans (show 2 ≤ 3 by decide)
  have r' := (degR (degD i a) (degD c a)).trans (show 2 ≤ 3 by decide)
  have s' := (degR (degD j a) (degD b a)).trans (show 2 ≤ 3 by decide)
  rw [selectorIdentity, diff]
  have he := subD (subD ((mult i a e e').add (mult j a e e')) (mult b a e e')) (mult c a e e')
  have hr := (mult c a r r').add (mult j a r r')
  have hs := (mult b a s s').add (mult i a s s')
  have hq := mult i a (edge ca) ((degH (degD ..)).trans (by decide))
  have hp := mult j a (edge ba) ((degH (degD ..)).trans (by decide))
  exact subD (subD (subD (subD ((he.add hr).add hs) hq) hp) (fieldD G i a)) (fieldD G j a)

/-- Only the first two products in this argument may need degree four. -/
private lemma finish {i b a : V} (ba : G.Adj b a)
    (h : D G (S (d i a) (d b a))) : PC3Refutable (color3System G) 4 := by
  let x := d i a
  let p := d b a
  have hx := degD i a
  have hp := degD b a
  have xx : D G (x^2) := by
    rw [show x^2 = x*S x p + p*F x by unfold S F; ring]
    exact (mult i a h (degS hx hp)).add (mult b a (fieldD G i a) (degF hx))
  have sq : (x^2).totalDegree ≤ 3 := (totalDegree_pow ..).trans (by change 2*(d i a).totalDegree ≤ 3; omega)
  have sum : D G (x+p) := by
    rw [show x+p = S x p + p*x^2 by unfold S; ring]
    exact h.add (mult b a xx sq)
  have ds : (x+p).totalDegree ≤ 3 :=
    (totalDegree_add ..).trans (max_le (hx.trans (by decide)) (hp.trans (by decide)))
  have eq : (1 : P V) = x^2 + p*(x+p) - x*(x+p) - H p := by unfold H; ring
  change D G 1
  rw [eq]
  exact subD (subD (xx.add (mult b a sum ds)) (mult i a sum ds)) (edge ba)

/-- An odd closed walk with a common apex and a shadow for each occurrence
    suffices. The walk may revisit vertices. -/
theorem oddLift {k : ℕ} (odd : k % 2 = 1) (a : V) (u b : ℕ → V)
    (hu : u k = u 0) (hb : b k = b 0)
    (spoke : ∀ i, G.Adj (b i) a)
    (base : ∀ i, G.Adj (u i) (u (i+1)))
    (left : ∀ i, G.Adj (u i) (b (i+1)))
    (right : ∀ i, G.Adj (u (i+1)) (b i)) :
    PC3Refutable (color3System G) 4 := by
  let s := fun j => S (d (u j) a) (d (b j) a)
  have step (i : ℕ) : D G (s i + s (i+1)) :=
    opposite (base i) (left i) (right i) (spoke i) (spoke (i+1))
  have walk (i : ℕ) : D G (if i%2=0 then s 0 - s i else s 0 + s i) := by
    induction i with
    | zero => simpa using (PC3Derivable.zero (F:=color3System G) (B:=4))
    | succ i ih =>
      by_cases even : i%2 = 0
      · rw [ite_eq_right (by omega)]
        rw [ite_eq_left even] at ih
        rw [show s 0 + s (i+1) = (s 0 - s i) + (s i + s (i+1)) by ring]
        exact ih.add (step i)
      · rw [ite_eq_left (by omega)]
        rw [ite_eq_right even] at ih
        rw [show s 0 - s (i+1) = (s 0 + s i) - (s i + s (i+1)) by ring]
        exact subD ih (step i)
  have h := walk k
  have wrap : s k = s 0 := by unfold s; rw [hu, hb]
  rw [ite_eq_right (by omega),wrap] at h
  have he : (s 0 + s 0) + (s 0 + s 0) = s 0 := by
    linear_combination s 0 * (charThree (V:=V))
  have result := h.add h
  rw [he] at result
  exact finish (spoke 0) result

end Section208

/-- The statement of OpenGoat L-pcx-763, with no added hypotheses. -/
theorem PEqualNP.Outside.L_pcx_763 :
    ∀ k : ℕ, 3 ≤ k → k % 2 = 1 →
      PEqualNP.ProofComplexity.PC3Refutable
        (PEqualNP.ProofComplexity.color3System
          (PEqualNP.ProofComplexity.genMycielski k 2)) 4 := by
  intro k hk odd
  have pos : 0 < k := by omega
  let a : Fin (2*k+1) := ⟨2*k,by omega⟩
  let u : ℕ → Fin (2*k+1) := fun i => ⟨i%k, by have := Nat.mod_lt i pos; omega⟩
  let b : ℕ → Fin (2*k+1) := fun i => ⟨k + i%k, by have := Nat.mod_lt i pos; omega⟩
  have hu : u k = u 0 := by apply Fin.ext; simp [u]
  have hb : b k = b 0 := by apply Fin.ext; simp [b]
  have bounds (i : ℕ) : (u i).val < k := Nat.mod_lt i pos
  have bounds' (i : ℕ) : k ≤ (b i).val ∧ (b i).val < 2*k := by
    dsimp [b]; have := Nat.mod_lt i pos; omega
  have divU (i : ℕ) : (u i).val / k = 0 := Nat.div_eq_of_lt (bounds i)
  have divB (i : ℕ) : (b i).val / k = 1 := by
    dsimp [b]; rw [Nat.add_div_left _ pos, Nat.div_eq_of_lt (Nat.mod_lt i pos)]
  have modU (i : ℕ) : (u i).val % k = i%k := Nat.mod_mod _ _
  have modB (i : ℕ) : (b i).val % k = i%k := by simp [b]
  have cyc (i : ℕ) : cycleAdj k (i%k) ((i+1)%k) := Or.inl (Nat.mod_add_mod ..)
  have neq (i : ℕ) : u i ≠ u (i+1) := by
    intro he
    have eq : i % k = (i+1) % k := congrArg Fin.val he
    have hi := Nat.mod_lt i pos
    have aux : (i%k + 1) % k = i % k := (Nat.mod_add_mod ..).trans eq.symm
    by_cases ht : i%k + 1 < k
    · rw [Nat.mod_eq_of_lt ht] at aux; omega
    · rw [show i%k+1=k by omega, Nat.mod_self] at aux; omega
  have cross (i j : ℕ) (h : cycleAdj k (i%k) (j%k)) :
      (genMycielski k 2).Adj (u i) (b j) := by
    have h1 := bounds i
    obtain ⟨h2,h3⟩ := bounds' j
    refine ⟨by intro he; rw [he] at h1; omega, Or.inr (Or.inl ⟨by omega,h3,Or.inl ?_,?_⟩)⟩
    · rw [divU,divB]
    · rw [modU,modB]; exact h
  apply Section208.oddLift odd a u b hu hb
  · intro i
    have ha : a.val = 2*k := rfl
    have h := (bounds' i).2
    exact ⟨by intro he; rw [he, ha] at h; omega,
      Or.inr (Or.inr (Or.inr ⟨ha,h,by rw [divB]⟩))⟩
  · intro i
    exact ⟨neq i, Or.inl ⟨bounds i,bounds (i+1),cyc i⟩⟩
  · intro i; exact cross i (i+1) (cyc i)
  · intro i; exact cross (i+1) i (Or.symm (cyc i))
end


/-! A degree-three linear functional for triangle-free graphs.
The functional need not be an expectation with respect to a probability measure. -/
noncomputable section
namespace Moment208
open MvPolynomial
open scoped Classical
abbrev K := ZMod 3
abbrev P (V : Type) := MvPolynomial V K
variable {V : Type} (G : SimpleGraph V) (w : V → K)

def repeated (a b : V) : K :=
  if a=b then w a else if G.Adj a b then w b - w a else 0

def pick (a b c : V) : K :=
  if (G.Adj a b ∧ G.Adj a c) ∨ (¬ G.Adj a b ∧ ¬ G.Adj a c ∧ G.Adj b c)
    then w a else 0

def tri (a b c : V) : K :=
  if a=b then repeated G w a c
  else if a=c then repeated G w a b
  else if b=c then repeated G w b a
  else pick G w a b c + pick G w b c a + pick G w c a b

lemma pswap (a b c : V) : pick G w a b c = pick G w a c b := by
  have e : G.Adj b c ↔ G.Adj c b := ⟨fun h => h.symm, fun h => h.symm⟩
  by_cases h : G.Adj a b <;> by_cases g : G.Adj a c <;> simp [pick,e,h,g]

lemma tri12 (a b c : V) : tri G w a b c = tri G w b a c := by
  by_cases e : a=b
  · subst b; rfl
  by_cases f : a=c
  · subst c; simp [tri,e,Ne.symm e]
  by_cases g : b=c
  · subst c; simp [tri,e,Ne.symm e]
  simp only [tri, ite_eq_right e, ite_eq_right (Ne.symm e), ite_eq_right f, ite_eq_right g]
  rw [pswap G w a b c, pswap G w b c a, pswap G w c a b]
  ac_rfl

lemma tri23 (a b c : V) : tri G w a b c = tri G w a c b := by
  by_cases e : a=b
  · subst b; simp [tri]; rintro rfl; rfl
  by_cases f : a=c
  · subst c; simp [tri,e]
  by_cases g : b=c
  · subst c; rfl
  simp only [tri, ite_eq_right e, ite_eq_right f, ite_eq_right g, ite_eq_right (Ne.symm g)]
  rw [pswap G w a b c, pswap G w b c a, pswap G w c a b]
  ac_rfl

def score : List V → K
  | [i] => w i
  | [i,j,k] => tri G w i j k
  | _ => 0

lemma scorePerm {l l' : List V} (p : l.Perm l') :
    ∀ z : List V, score G w (z++l) = score G w (z++l') := by
  induction p with
  | nil => intro; rfl
  | cons i _ ih => intro z; simpa using ih (z++[i])
  | trans _ _ ih jh => intro z; exact (ih z).trans (jh z)
  | swap i j l =>
    intro z
    rcases z with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d,t⟩⟩⟩⟩
    · rcases l with _ | ⟨c, _ | ⟨d,t⟩⟩
      · rfl
      · exact tri12 G w j i c
      · rfl
    · rcases l with _ | ⟨c,t⟩
      · exact tri23 G w a j i
      · rfl
    · rfl
    · rfl
    · rfl

def moment : Multiset V → K :=
  Quot.lift (score G w) (fun _ _ p => scorePerm G w p [])

def T : P V →ₗ[K] K :=
  (Finsupp.linearCombination K (fun s : V →₀ ℕ => moment G w s.toMultiset)).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

lemma onMono (s : V →₀ ℕ) (c : K) :
    T G w (monomial s c) = c * moment G w s.toMultiset := by
  change Finsupp.linearCombination K (fun t : V →₀ ℕ => moment G w t.toMultiset)
    (Finsupp.single s c) = _
  rw [Finsupp.linearCombination_single]; rfl

lemma join (i : V) (s : V →₀ ℕ) (c : K) :
    X i * monomial s c = monomial (Finsupp.single i 1 + s) c := by
  rw [monomial_single_add, pow_one]

@[simp] lemma T1 (i : V) : T G w (X i) = w i := by
  rw [MvPolynomial.X, onMono, Finsupp.toMultiset_single, one_nsmul, one_mul]; rfl
@[simp] lemma T2 (i j : V) : T G w (X i * X j) = 0 := by
  change T G w (X i * monomial (Finsupp.single j 1) 1) = 0
  rw [join, onMono]
  simp only [Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul, one_mul]
  rfl
@[simp] lemma T3 (i j k : V) : T G w (X i * (X j * X k)) = tri G w i j k := by
  change T G w (X i * (X j * monomial (Finsupp.single k 1) 1)) = _
  rw [join, join, onMono]
  simp only [Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul, one_mul]
  rfl
@[simp] lemma T4 (i j k l : V) : T G w (X i * (X j * (X k * X l))) = 0 := by
  change T G w (X i * (X j * (X k * monomial (Finsupp.single l 1) 1))) = _
  rw [join, join, join, onMono]
  simp only [Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul, one_mul]
  rfl
end Moment208
end


open MvPolynomial
open PEqualNP.ProofComplexity
noncomputable section
namespace Moment208
open scoped Classical
variable {V : Type} (G : SimpleGraph V) (w : V → K)

def TF : Prop := ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c

/-- The only compatibility equation for cubic moments. -/
lemma localIdentity (ht : TF G) {i j : V} (e : G.Adj i j) (a : V) :
    tri G w a i i + tri G w a i j + tri G w a j j = w a := by
  have ne := e.ne
  have en := e.symm
  by_cases ai : a=i
  · subst a; simp [tri, repeated, ne, en, e, Ne.symm ne]
  by_cases aj : a=j
  · subst a; simp [tri, repeated, ne, en, e, Ne.symm ne]
  have h1 : G.Adj i a ↔ G.Adj a i := ⟨fun h => h.symm,fun h => h.symm⟩
  have h2 : G.Adj j a ↔ G.Adj a j := ⟨fun h => h.symm,fun h => h.symm⟩
  by_cases A : G.Adj a i
  · have B := ht a i j A e
    simp [tri,repeated,pick,ai,aj,ne,Ne.symm ai,Ne.symm aj,h1,h2,A,B,e,en]
  · by_cases B : G.Adj a j <;>
      simp [tri,repeated,pick,ai,aj,ne,Ne.symm ai,Ne.symm aj,h1,h2,A,B,e,en]

lemma shiftScore (i j : V) (s : Multiset V) (h : s.card ≤ 2) :
    moment G w ({i} + ({j} + s)) = moment G (tri G w i j) s := by
  induction s using Quot.inductionOn with
  | _ l =>
    change l.length ≤ 2 at h
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c,t⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · simp at h

/-- The product degree condition is checked before reduction. It forces
    the input of every legal mulX step to be supported in degree at most 2. -/
lemma twoSteps (i j : V) (f : P V) (h : (X j * f).totalDegree ≤ 3) :
    T G w (X i * (X j * f)) = T G (tri G w i j) f := by
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [Finset.mul_sum, Finset.mul_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hs' : Finsupp.single j 1 + s ∈ (X j * f).support := by
    rw [MvPolynomial.mem_support_iff, coeff_X_mul]
    exact MvPolynomial.mem_support_iff.mp hs
  have hl : (Finsupp.single j 1 + s).toMultiset.card ≤ 3 := by
    rw [Finsupp.card_toMultiset]; exact (le_totalDegree hs').trans h
  simp only [Finsupp.toMultiset_add,Finsupp.toMultiset_single,one_nsmul,
    Multiset.card_add,Multiset.card_singleton] at hl
  rw [join,join,onMono,onMono]
  simp only [Finsupp.toMultiset_add,Finsupp.toMultiset_single,one_nsmul]
  rw [shiftScore G w i j _ (by omega)]

private lemma three : (3 : P V) = 0 := by
  simpa only [map_ofNat, map_zero] using congrArg (C : K →+* P V) (show (3 : K) = 0 by decide)

private lemma crossEq (i j : V) :
    ((X i-X j)^2 : P V) = X i*X i + X i*X j + X j*X j := by
  calc
    _ = X i*X i + X i*X j + X j*X j - 3*(X i*X j) := by ring
    _ = _ := by rw [three,zero_mul,sub_zero]

/-- The invariant keeps both the test and every once-shifted test.
    It is preserved by derivations of arbitrary length. -/
lemma invariant (ht : TF G) {f : P V} (h : PC3Derivable (color3System G) 3 f) :
    ∀ t : V → K, T G t f = 0 ∧ ∀ i, T G t (X i * f) = 0 := by
  induction h with
  | ax hp _ =>
    intro t
    rcases hp with ⟨j,rfl⟩ | ⟨i,j,e,rfl⟩
    · rw [show (X j ^ 3 : P V) = X j * (X j * X j) by ring]
      constructor
      · simp [tri, repeated]
      · intro i; simp [mul_sub]
    · rw [crossEq]
      constructor
      · rw [map_sub, map_add, map_add,T2,T2,T2]
        have ht1 : T G t 1 = 0 := by rw [MvPolynomial.one_def,onMono,Finsupp.toMultiset_zero,one_mul]; rfl
        rw [ht1]; simp
      · intro a
        rw [mul_sub, mul_add, mul_add, mul_one, map_sub,map_add,map_add,T3,T3,T3,T1,
          localIdentity G t ht e a,sub_self]
  | zero => intro t; simp
  | add _ _ h₁ h₂ =>
    intro t
    constructor
    · rw [map_add,(h₁ t).1,(h₂ t).1,add_zero]
    · intro i; rw [mul_add,map_add,(h₁ t).2,(h₂ t).2,add_zero]
  | smul c _ ih =>
    intro t
    constructor
    · rw [map_smul,(ih t).1,smul_zero]
    · intro i; rw [mul_smul_comm,map_smul,(ih t).2,smul_zero]
  | mulX j _ bound ih =>
    intro t
    refine ⟨(ih t).2 j,fun i => ?_⟩
    rw [twoSteps G t i j _ bound]
    exact (ih _).1

lemma emptyCase [IsEmpty V] {f : P V} (h : PC3Derivable (color3System G) 3 f) : f = 0 := by
  induction h with
  | ax hp _ =>
    rcases hp with ⟨j,_⟩ | ⟨i,_⟩
    · exact isEmptyElim j
    · exact isEmptyElim i
  | zero => rfl
  | add _ _ h₁ h₂ => rw [h₁,h₂,add_zero]
  | smul c _ h => rw [h,smul_zero]
  | mulX j => exact isEmptyElim j

theorem noDegreeThree (ht : TF G) : ¬PC3Refutable (color3System G) 3 := by
  intro h
  cases isEmpty_or_nonempty V with
  | inl emp => exact one_ne_zero (emptyCase G h)
  | inr non =>
    obtain ⟨i⟩ := non
    have q := (invariant G ht h (fun _ => 1)).2 i
    rw [mul_one, T1] at q
    exact one_ne_zero q
end Moment208

theorem PEqualNP.Outside.L_pcx_758 :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ a b c : Fin n, G.Adj a b → G.Adj b c → ¬ G.Adj a c) →
      ¬ PC3Refutable (color3System G) 3 :=
  fun _ G h => Moment208.noDegreeThree G h

theorem PEqualNP.Outside.L_pcx_751 :
    ¬ PC3Refutable (color3System (genMycielski 5 2)) 3 := by
  apply PEqualNP.Outside.L_pcx_758
  decide +kernel
end

open PEqualNP.ProofComplexity

theorem PEqualNP.Outside.L_pcx_752 :
    PC3Refutable (color3System (genMycielski 5 2)) 4 :=
  PEqualNP.Outside.L_pcx_763 5 (by decide) (by decide)

namespace Section208

private lemma oneStep {k i j : ℕ} (hi : i < k) (hc : (i+1)%k = j) :
    i+1=j ∨ (i+1=k ∧ j=0) := by
  by_cases h : i+1 < k
  · exact Or.inl ((Nat.mod_eq_of_lt h).symm.trans hc)
  · have e : i+1=k := by omega
    rw [e, Nat.mod_self] at hc
    exact Or.inr ⟨e,hc.symm⟩

private lemma stepCases {k i j : ℕ} (hi : i<k) (hj : j<k) (e : cycleAdj k i j) :
    i+1=j ∨ j+1=i ∨ (i+1=k ∧ j=0) ∨ (j+1=k ∧ i=0) := by
  rcases e with h|h
  · have := oneStep hi h; omega
  · have := oneStep hj h; omega

private lemma cycleTF {k i j t : ℕ} (hk : 4 ≤ k) (hi : i<k) (hj : j<k) (ht : t<k)
    (a : cycleAdj k i j) (b : cycleAdj k j t) (c : cycleAdj k i t) : False := by
  have x := stepCases hi hj a
  have y := stepCases hj ht b
  have z := stepCases hi ht c
  omega

private lemma levelOne {k v : ℕ} (hk : 0 < k) (hv : v < 2*k) :
    v/k = 1 ↔ k ≤ v := by
  by_cases h : v < k
  · rw [Nat.div_eq_of_lt h]; omega
  · have he : v = k+(v-k) := by omega
    conv_lhs => lhs; rw [he,Nat.add_div_left _ hk,Nat.div_eq_of_lt (show v-k<k by omega)]
    omega

private lemma project {k : ℕ} (hk : 0 < k) {u v : Fin (2*k+1)}
    (h : (genMycielski k 2).Adj u v) :
    (u.val=2*k ∧ k ≤ v.val ∧ v.val<2*k) ∨
    (v.val=2*k ∧ k ≤ u.val ∧ u.val<2*k) ∨
    ((u.val<k ∨ v.val<k) ∧ u.val<2*k ∧ v.val<2*k ∧
        cycleAdj k (u.val%k) (v.val%k)) := by
  rcases h.2 with ⟨hu,hv,e⟩ | ⟨hu,hv,d,e⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · refine Or.inr (Or.inr ⟨Or.inl hu,by omega,by omega,?_⟩)
    rwa [Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv]
  · have x := levelOne hk hu
    have y := levelOne hk hv
    exact Or.inr (Or.inr ⟨by omega,hu,hv,e⟩)
  · exact Or.inl ⟨a,(levelOne hk b).mp (by omega),b⟩
  · exact Or.inr (Or.inl ⟨a,(levelOne hk b).mp (by omega),b⟩)

theorem triangleFreeGM (k : ℕ) (hk : 4 ≤ k) : Moment208.TF (genMycielski k 2) := by
  intro a b c hab hbc hac
  have h : 0 < k := by omega
  have x := project h hab
  have y := project h hbc
  have z := project h hac
  have t := cycleTF hk (Nat.mod_lt a.val h) (Nat.mod_lt b.val h) (Nat.mod_lt c.val h)
  rcases x with x|x|x <;> rcases y with y|y|y <;> rcases z with z|z|z <;> try omega
  exact t x.2.2.2 y.2.2.2 z.2.2.2

theorem weaken {V : Type} {G : SimpleGraph V} {d n : ℕ}
    (h : d ≤ n) {f} (pf : PC3Derivable (color3System G) d f) :
    PC3Derivable (color3System G) n f := by
  induction pf with
  | ax hp bd => exact .ax hp (bd.trans h)
  | zero => exact .zero
  | add _ _ p q => exact .add p q
  | smul a _ p => exact .smul a p
  | mulX j _ bd p => exact .mulX j p (bd.trans h)

/-- Exact threshold for the specified PC3 system, for all odd k ≥ 5. -/
theorem exactDegree (k : ℕ) (hk : 5 ≤ k) (ho : k%2=1) (d : ℕ) :
    PC3Refutable (color3System (genMycielski k 2)) d ↔ 4 ≤ d := by
  constructor
  · intro pf
    by_contra hn
    exact Moment208.noDegreeThree _ (triangleFreeGM k (by omega))
      (weaken (show d ≤ 3 by omega) pf)
  · intro hn
    exact weaken hn (PEqualNP.Outside.L_pcx_763 k (by omega) ho)
end Section208
-- Exact types transcribed from the public JSON statements, without extra parameters.
example : ¬ PEqualNP.ProofComplexity.PC3Refutable (PEqualNP.ProofComplexity.color3System (PEqualNP.ProofComplexity.genMycielski 5 2)) 3 :=
  PEqualNP.Outside.L_pcx_751

example : PEqualNP.ProofComplexity.PC3Refutable (PEqualNP.ProofComplexity.color3System (PEqualNP.ProofComplexity.genMycielski 5 2)) 4 :=
  PEqualNP.Outside.L_pcx_752

example : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (∀ a b c : Fin n, G.Adj a b → G.Adj b c → ¬ G.Adj a c) → ¬ PEqualNP.ProofComplexity.PC3Refutable (PEqualNP.ProofComplexity.color3System G) 3 :=
  PEqualNP.Outside.L_pcx_758

example : ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → PEqualNP.ProofComplexity.PC3Refutable (PEqualNP.ProofComplexity.color3System (PEqualNP.ProofComplexity.genMycielski k 2)) 4 :=
  PEqualNP.Outside.L_pcx_763

#print axioms PEqualNP.Outside.L_pcx_751
#print axioms PEqualNP.Outside.L_pcx_752
#print axioms PEqualNP.Outside.L_pcx_758
#print axioms PEqualNP.Outside.L_pcx_763
#print axioms Section208.oddLift
#print axioms Section208.exactDegree
#check Section208.exactDegree
