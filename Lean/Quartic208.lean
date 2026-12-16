import PEqualNP.Defs.ProofComplexityPC3
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! A quartic moment extension for graphs of odd girth at least seven.
    The convention is the strict unreduced PC3 degree of open-goat/pequalnp-proofs. -/
open MvPolynomial PEqualNP.ProofComplexity
noncomputable section
namespace Quartic208
open scoped Classical
abbrev K := ZMod 3
abbrev P (V : Type) := MvPolynomial V K
variable {V : Type} {G : SimpleGraph V}

structure Sparse (G : SimpleGraph V) : Prop where
  tri : ∀ i j k, G.Adj i j → G.Adj j k → ¬G.Adj i k
  five : ∀ i j k l m, G.Adj i j → G.Adj j k → G.Adj k l → G.Adj l m → ¬G.Adj m i

structure Data (G : SimpleGraph V) where
  c : K
  w : V → V → K
  sym : ∀ i j, w i j = w j i
  edge : ∀ i j, G.Adj i j → w i i + w i j + w j j = c

namespace Data
variable (t : Data G)

def H (i j : V) : K :=
  if i=j then t.w i i else if G.Adj i j then -t.w i j
  else if ∃ u, G.Adj i u ∧ G.Adj u j then 0 else t.w i i + t.w i j + t.w j j

lemma Hsym (i j : V) : t.H i j = t.H j i := by
  by_cases h : i=j
  · subst j; rfl
  have h' : G.Adj i j ↔ G.Adj j i := ⟨fun e => e.symm,fun e => e.symm⟩
  have ex : (∃ u, G.Adj i u ∧ G.Adj u j) ↔ (∃ u, G.Adj j u ∧ G.Adj u i) :=
    ⟨fun ⟨u,a,b⟩ => ⟨u,b.symm,a.symm⟩,fun ⟨u,a,b⟩ => ⟨u,b.symm,a.symm⟩⟩
  simp only [H,h,Ne.symm h, ite_false,h',ex,t.sym i j]
  rw [show t.w i i + t.w j i + t.w j j = t.w j j + t.w j i + t.w i i by ring]

@[simp] lemma Hii (i : V) : t.H i i = t.w i i := by simp [H]

lemma H1 {i j : V} (a : G.Adj i j) : t.H i j = -t.w i j := by simp [H,a.ne,a]

lemma H2 (g : Sparse G) {i j k : V} (a : G.Adj i j) (b : G.Adj j k) (d : i ≠ k) :
    t.H i k = 0 := by
  have q : ∃ u, G.Adj i u ∧ G.Adj u k := ⟨j,a,b⟩
  simp [H,d,g.tri _ _ _ a b,q]

lemma H3 (g : Sparse G) {i j k l : V} (a : G.Adj i j) (b : G.Adj j k) (e : G.Adj k l)
    (ne : ¬G.Adj i l) : t.H i l = t.w i i + t.w i l + t.w l l := by
  have d : i ≠ l := by rintro rfl; exact g.tri _ _ _ a b e.symm
  have z : ¬∃ u, G.Adj i u ∧ G.Adj u l := by
    rintro ⟨u,x,y⟩;exact g.five _ _ _ _ _ a b e y.symm x.symm
  simp [H,d,ne,z]

/-- Value of Xi^2 Xj Xk. -/
def D (i j k : V) : K :=
  if j=k then t.H i j else if G.Adj j k then t.w i i - t.H i j - t.H i k
  else if G.Adj i j then (if G.Adj i k then t.w i i - t.c else 0)
  else if G.Adj i k then 0 else t.w j k

lemma Dsym (i j k : V) : t.D i j k = t.D i k j := by
  by_cases h : j=k
  · subst k;rfl
  have h' : G.Adj j k ↔ G.Adj k j := ⟨fun e => e.symm,fun e => e.symm⟩
  simp only [D,h,Ne.symm h,ite_false,h',t.sym j k]
  rw [show t.w i i - t.H i j - t.H i k = t.w i i - t.H i k - t.H i j by ring]
  by_cases a : G.Adj i j <;> by_cases b : G.Adj i k <;> simp [a,b]

@[simp] lemma Dii (i j : V) : t.D i j j = t.H i j := by simp [D]
lemma De {j k : V} (i : V) (e : G.Adj j k) :
    t.D i j k = t.w i i - t.H i j - t.H i k := by simp [D,e.ne,e]
@[simp] lemma Dfirst (i k : V) : t.D i i k = t.w i k := by
  by_cases a : i=k
  · subst k; simp
  by_cases b : G.Adj i k
  · rw [t.De _ b,t.Hii,t.H1 b];ring
  simp [D,a,b]

lemma cancel (g : Sparse G) {i j : V} (a : G.Adj i j) (k : V) :
    t.D i j k + t.D j i k = 0 := by
  by_cases di : i=k
  · subst k; rw [t.Dsym,t.Dfirst,t.Dii,t.Hsym,t.H1 a];ring
  by_cases dj : j=k
  · subst k; rw [t.Dii,t.Dsym j,t.Dfirst,t.H1 a,t.sym j i];ring
  by_cases b : G.Adj i k
  · have n := g.tri _ _ _ a.symm b
    rw [t.De _ b,t.H2 g a.symm b dj,t.Hsym j i,t.H1 a]
    simp only [D,dj,n,ite_false,a,b,ite_true]
    rw [←t.edge _ _ a]; ring
  by_cases c : G.Adj j k
  · rw [t.De _ c,t.H2 g a c di,t.H1 a]
    simp only [D,di,b,ite_false,a.symm,c,ite_true]
    rw [←t.edge _ _ a];ring
  simp [D,di,dj,a,a.symm,b,c]

def Q (i j k l : V) := t.w k l - t.D i k l - t.D j k l
lemma Q12 (i j k l : V) : t.Q i j k l = t.Q j i k l := by unfold Q;ring
lemma Q34 (i j k l : V) : t.Q i j k l = t.Q i j l k := by
  unfold Q; rw [t.sym k l,t.Dsym i k l,t.Dsym j k l]
lemma Qpair {i j : V} (a : G.Adj i j) (k : V) :
    t.Q i j k k = t.D k i j := by
  rw [Q,t.Dii,t.Dii,t.Hsym i k,t.Hsym j k,t.De _ a]
lemma Qfirst (g : Sparse G) {i j : V} (a : G.Adj i j) (l : V) :
    t.Q i j i l = t.D i j l := by
  rw [Q,t.Dfirst,eq_neg_of_add_eq_zero_left (t.cancel g a l)];ring
end Data

namespace Data
variable (t : Data G)
lemma Qdis {i j k l : V} (a : G.Adj i j) (b : G.Adj k l) :
    t.Q i j k l = t.Q k l i j := by
  rw [Q,Q,t.De _ b,t.De _ b,t.De _ a,t.De _ a,t.Hsym k i,t.Hsym k j,
    t.Hsym l i,t.Hsym l j]
  rw [show t.w i j = t.c-t.w i i-t.w j j by rw [←t.edge _ _ a];ring,
      show t.w k l = t.c-t.w k k-t.w l l by rw [←t.edge _ _ b];ring]
  ring

lemma Qpath (g : Sparse G) {i j k l : V} (a : G.Adj i j) (b : G.Adj i k)
    (d : j ≠ k) (di : i ≠ l) (e : G.Adj j l) (n : ¬G.Adj k l) :
    t.Q i j k l = t.Q i k j l := by
  have jk := g.tri _ _ _ a.symm b
  have il := g.tri _ _ _ a e
  have kl : k ≠ l := by rintro rfl;exact jk e
  rw [Q,Q,t.De _ e,t.De _ e,t.H1 a,t.H2 g a e di,
      t.H2 g b.symm a d.symm,t.H3 g b.symm a e n]
  simp only [D,kl,n,ite_false,b,il,jk,e,ite_true]
  rw [show t.w i j = t.c-t.w i i-t.w j j by rw [←t.edge _ _ a];ring,
      show t.w j l = t.c-t.w j j-t.w l l by rw [←t.edge _ _ e];ring];ring

lemma Qshare (g : Sparse G) {i j : V} (a : G.Adj i j) {k : V} (b : G.Adj i k)
    (l : V) : t.Q i j k l = t.Q i k j l := by
  by_cases d : j=k
  · subst k;rfl
  have jk := g.tri _ _ _ a.symm b
  have kj := g.tri _ _ _ b.symm a
  by_cases il : i=l
  · subst l;rw [t.Q34,t.Qfirst g a,t.Dsym,t.Q34 i k,t.Qfirst g b]
  by_cases jl : j=l
  · subst l;rw [t.Q34,t.Q12,t.Qfirst g a.symm,t.Qpair b]
  by_cases kl : k=l
  · subst l;rw [t.Qpair a,t.Q34 i k,t.Q12 i k,t.Qfirst g b.symm]
  by_cases e : G.Adj j l
  · by_cases f : G.Adj k l
    · rw [Q,Q,t.De _ f,t.De _ f,t.De _ e,t.De _ e,t.H1 a,t.H1 b,t.H1 e,t.H1 f,
        t.Hsym k j]
      rw [show t.w i j = t.c-t.w i i-t.w j j by rw [←t.edge _ _ a];ring,
          show t.w i k = t.c-t.w i i-t.w k k by rw [←t.edge _ _ b];ring,
          show t.w j l = t.c-t.w j j-t.w l l by rw [←t.edge _ _ e];ring,
          show t.w k l = t.c-t.w k k-t.w l l by rw [←t.edge _ _ f];ring];ring
    · exact t.Qpath g a b d il e f
  by_cases f : G.Adj k l
  · exact (t.Qpath g b a (Ne.symm d) il f e).symm
  simp only [Q,D,kl,jl,f,e,b,a,jk,kj,ite_true,ite_false];ring

def active (G : SimpleGraph V) (i j : V) := i=j ∨ G.Adj i j
def val (i j k l : V) : K := if i=j then t.D i k l else t.Q i j k l
def candidate (i j k l : V) (z : K) : Prop := active G i j ∧ z=t.val i j k l
def choices (i j k l : V) (z : K) : Prop :=
  t.candidate i j k l z ∨ t.candidate i k j l z ∨ t.candidate i l j k z ∨
  t.candidate j k i l z ∨ t.candidate j l i k z ∨ t.candidate k l i j z

lemma cand12 (i j k l : V) (z : K) : t.candidate i j k l z ↔ t.candidate j i k l z := by
  by_cases a : i=j
  · subst j;rfl
  have h : G.Adj i j ↔ G.Adj j i := ⟨fun e => e.symm,fun e => e.symm⟩
  simp [candidate,active,val,h,a,Ne.symm a,t.Q12 i j]
lemma val34 (i j k l : V) : t.val i j k l = t.val i j l k := by
  simp only [val,t.Dsym i k l,t.Q34 i j k l]
lemma cand34 (i j k l : V) (z : K) : t.candidate i j k l z ↔ t.candidate i j l k z := by
  unfold candidate;rw [t.val34 i j k l]
lemma vshare (g : Sparse G) {i j k : V} (a : active G i j) (b : active G i k)
    (l : V) : t.val i j k l = t.val i k j l := by
  rcases a with rfl | a <;> rcases b with rfl | b
  · rfl
  · simp [val,b.ne,t.Qfirst g b]
  · simp [val,a.ne,t.Qfirst g a]
  · simp only [val,a.ne,b.ne,ite_false,t.Qshare g a b l]
lemma vdis {i j k l : V} (a : active G i j) (b : active G k l) :
    t.val i j k l = t.val k l i j := by
  rcases a with rfl | a <;> rcases b with rfl | b
  · simp [val,t.Hsym i k]
  · simp [val,b.ne,t.Qpair b]
  · simp [val,a.ne,t.Qpair a]
  · simp only [val,a.ne,b.ne,ite_false,t.Qdis a b]

def pick (p : K → Prop) := if h : ∃ z, p z then Classical.choose h else 0
def M (i j k l : V) := pick (t.choices i j k l)

lemma M12 (i j k l : V) : t.M i j k l = t.M j i k l := by
  unfold M;congr 1;funext z;apply propext;unfold choices
  rw [t.cand12 i j k l,t.cand34 k l i j];tauto
lemma M23 (i j k l : V) : t.M i j k l = t.M i k j l := by
  unfold M;congr 1;funext z;apply propext;unfold choices
  rw [t.cand12 j k i l,t.cand34 i l j k];tauto
lemma M34 (i j k l : V) : t.M i j k l = t.M i j l k := by
  unfold M;congr 1;funext z;apply propext;unfold choices
  rw [t.cand12 k l i j,t.cand34 i j k l];tauto

lemma fixed (g : Sparse G) {i j : V} (a : active G i j) (k l : V) :
    t.M i j k l = t.val i j k l := by
  have e : ∃ z, t.choices i j k l z := ⟨_,Or.inl ⟨a,rfl⟩⟩
  have w : t.choices i j k l (t.M i j k l) := by
    unfold M pick; rw [dite_eq_left e];exact Classical.choose_spec e
  have y := (t.cand12 _ _ _ _ _).mp (show t.candidate i j k l (t.val i j k l) from ⟨a,rfl⟩)
  rcases w with ⟨_,h⟩|⟨b,h⟩|⟨b,h⟩|⟨b,h⟩|⟨b,h⟩|⟨b,h⟩
  · exact h
  · exact h.trans (t.vshare g b a l)
  · rw [h,t.vshare g b a k,t.val34]
  · exact h.trans ((t.vshare g b y.1 l).trans y.2.symm)
  · exact h.trans ((t.vshare g b y.1 k).trans ((t.val34 j i l k).trans y.2.symm))
  · exact h.trans (t.vdis b a)

lemma Mrep (g : Sparse G) (i k l : V) : t.M i i k l = t.D i k l := by
  rw [t.fixed g (Or.inl rfl)];simp [val]
lemma Mrel (g : Sparse G) {i j : V} (a : G.Adj i j) (k l : V) :
    t.M k l i i + t.M k l i j + t.M k l j j = t.w k l := by
  have swap (s u v x : V) : t.M s u v x = t.M v x s u := by
    rw [t.M23,t.M12,t.M34 v s u x,t.M23 v s x u]
  rw [swap k l i i, swap k l i j,swap k l j j,t.Mrep g,t.Mrep g,t.fixed g (Or.inr a)]
  simp only [val,a.ne,ite_false,Q];ring

def shift (g : Sparse G) (i j : V) : Data G where
  c := t.w i j
  w := t.M i j
  sym := t.M34 i j
  edge := fun _ _ e => t.Mrel g e i j

def score : List V → K
  | [] => t.c
  | [i,j] => t.w i j
  | [i,j,k,l] => t.M i j k l
  | _ => 0

lemma scorePerm {l l' : List V} (p : l.Perm l') :
    ∀ z : List V, t.score (z++l) = t.score (z++l') := by
  induction p with
  | nil => intro; rfl
  | cons i _ ih => intro z; simpa using ih (z++[i])
  | trans _ _ ih jh => intro z; exact (ih z).trans (jh z)
  | swap i j l =>
    intro z
    rcases z with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e,r⟩⟩⟩⟩⟩
    · rcases l with _ | ⟨c, _ | ⟨d, _ | ⟨e,r⟩⟩⟩
      · exact t.sym j i
      · rfl
      · exact t.M12 j i c d
      · rfl
    · rcases l with _ | ⟨c, _ | ⟨d,r⟩⟩
      · rfl
      · exact t.M23 a j i c
      · rfl
    · rcases l with _ | ⟨c,r⟩
      · exact t.M34 a b j i
      · rfl
    · rfl
    · rfl
    · rfl

def moment : Multiset V → K :=
  Quot.lift (score t) (fun _ _ p => scorePerm t p [])

def T : P V →ₗ[K] K :=
  (Finsupp.linearCombination K (fun s : V →₀ ℕ => moment t s.toMultiset)).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

lemma onMono (s : V →₀ ℕ) (c : K) :
    T t (monomial s c) = c * moment t s.toMultiset := by
  change Finsupp.linearCombination K (fun u : V →₀ ℕ => moment t u.toMultiset)
    (Finsupp.single s c) = _
  rw [Finsupp.linearCombination_single]; rfl

lemma join (i : V) (s : V →₀ ℕ) (c : K) :
    X i * monomial s c = monomial (Finsupp.single i 1 + s) c := by
  rw [monomial_single_add, pow_one]

@[simp] lemma T1 (i : V) : T t (X i) = 0 := by
  rw [MvPolynomial.X, onMono, Finsupp.toMultiset_single, one_nsmul, one_mul]; rfl
@[simp] lemma T2 (i j : V) : T t (X i * X j) = t.w i j := by
  change T t (X i * monomial (Finsupp.single j 1) 1) = _
  rw [join, onMono]
  simp only [Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul, one_mul]
  rfl
@[simp] lemma T3 (i j k : V) : T t (X i * (X j * X k)) = 0 := by
  change T t (X i * (X j * monomial (Finsupp.single k 1) 1)) = _
  rw [join, join, onMono]
  simp only [Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul, one_mul]
  rfl
@[simp] lemma T4 (i j k l : V) : T t (X i * (X j * (X k * X l))) = t.M i j k l := by
  change T t (X i * (X j * (X k * monomial (Finsupp.single l 1) 1))) = _
  rw [join, join, join, onMono]
  simp only [Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul, one_mul]
  rfl

@[simp] lemma T0 : t.T 1 = t.c := by
  rw [MvPolynomial.one_def,onMono,Finsupp.toMultiset_zero,one_mul]; rfl
lemma shiftScore (g : Sparse G) (i j : V) (s : Multiset V) (h : s.card ≤ 3) :
    moment t ({i} + ({j} + s)) = moment (t.shift g i j) s := by
  induction s using Quot.inductionOn with
  | _ l =>
    change l.length ≤ 3 at h
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c,_ | ⟨d,s⟩⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · simp at h; omega

/-- The product degree condition is checked before reduction. It forces
    the input of every legal mulX step to be supported in degree at most 3. -/
lemma twoSteps (g : Sparse G) (i j : V) (f : P V) (h : (X j * f).totalDegree ≤ 4) :
    T t (X i * (X j * f)) = T (t.shift g i j) f := by
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [Finset.mul_sum, Finset.mul_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hs' : Finsupp.single j 1 + s ∈ (X j * f).support := by
    rw [MvPolynomial.mem_support_iff, coeff_X_mul]
    exact MvPolynomial.mem_support_iff.mp hs
  have hl : (Finsupp.single j 1 + s).toMultiset.card ≤ 4 := by
    rw [Finsupp.card_toMultiset]; exact (le_totalDegree hs').trans h
  simp only [Finsupp.toMultiset_add,Finsupp.toMultiset_single,one_nsmul,
    Multiset.card_add,Multiset.card_singleton] at hl
  rw [join,join,onMono,onMono]
  simp only [Finsupp.toMultiset_add,Finsupp.toMultiset_single,one_nsmul]
  rw [shiftScore t g i j _ (by omega)]

private lemma three : (3 : P V) = 0 := by
  simpa only [map_ofNat, map_zero] using congrArg (C : K →+* P V) (show (3 : K) = 0 by decide)

private lemma crossEq (i j : V) :
    ((X i-X j)^2 : P V) = X i*X i + X i*X j + X j*X j := by
  calc
    _ = X i*X i + X i*X j + X j*X j - 3*(X i*X j) := by ring
    _ = _ := by rw [three,zero_mul,sub_zero]

/-- The invariant keeps both the test and every once-shifted test.
    It is preserved by derivations of arbitrary length. -/
lemma invariant (g : Sparse G) {f : P V} (h : PC3Derivable (color3System G) 4 f) :
    ∀ t : Data G, T t f = 0 ∧ ∀ i, T t (X i * f) = 0 := by
  induction h with
  | ax hp _ =>
    intro t
    rcases hp with ⟨j,rfl⟩ | ⟨i,j,e,rfl⟩
    · rw [show (X j ^ 3 : P V) = X j * (X j * X j) by ring]
      constructor
      · simp
      · intro i
        simp only [mul_sub,map_sub,T4,T2]
        rw [t.M12,t.M23 j i,t.Mrep g,t.Dsym,t.Dfirst,t.sym j i,sub_self]
    · rw [crossEq]
      constructor
      · simp [t.edge _ _ e]
      · intro i; simp [mul_sub,mul_add]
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
    rw [twoSteps t g i j _ bound]
    exact (ih _).1


end Data

def unitTest (G : SimpleGraph V) : Data G where
  c := 1
  w := fun i j => if i=j then 0 else 1
  sym := fun i j => by by_cases h : i=j <;> simp [h,Ne.symm]
  edge := fun i j e => by simp [e.ne]

theorem noDegreeFour (g : Sparse G) : ¬PC3Refutable (color3System G) 4 := by
  intro h
  have eq := (Data.invariant g h (unitTest G)).1
  rw [Data.T0] at eq
  exact one_ne_zero (α := K) eq

end Quartic208
theorem PEqualNP.Outside.L_pcx_761 :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ a b c : Fin n, G.Adj a b → G.Adj b c → ¬ G.Adj a c) →
      (∀ a b c d e : Fin n, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → ¬ G.Adj e a) →
      ¬ PC3Refutable (color3System G) 4 :=
  fun _ _ a b => Quartic208.noDegreeFour ⟨a,b⟩
end

#print axioms PEqualNP.Outside.L_pcx_761
