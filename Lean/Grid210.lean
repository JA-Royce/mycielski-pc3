import Five210
import Moments209
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column
noncomputable section
namespace Sect210.Grid
inductive I where
  | a | b | c | d | e
  deriving DecidableEq, Repr
open I
abbrev MS := Multiset I
abbrev M := MS → K

def j (m : M) (s : MS) := m (c ::ₘ c ::ₘ e ::ₘ s) + m (b ::ₘ d ::ₘ d ::ₘ s)
    - m (a ::ₘ c ::ₘ c ::ₘ s) - m (b ::ₘ b ::ₘ d ::ₘ s) + m (a ::ₘ a ::ₘ c ::ₘ s)
    + m (a ::ₘ b ::ₘ b ::ₘ s) - m (a ::ₘ a ::ₘ b ::ₘ s) - m (e ::ₘ s) - m (c ::ₘ s)

structure Ok (m : M) (n : ℕ) : Prop where
  field : ∀ i s, Multiset.card s ≤ n → m (i ::ₘ i ::ₘ i ::ₘ s) = m (i ::ₘ s)
  top : ∀ s, Multiset.card s ≤ n+1 → m (e ::ₘ e ::ₘ s) = m s
  cubic : ∀ s, Multiset.card s ≤ n → j m s = 0

def step (m : M) (i : I) : M := fun s => m (i ::ₘ s)

lemma lower {m : M} (h : Ok m 3) (i : I) : Ok (step m i) 2 := by
  constructor
  · intro x s hs
    unfold step
    rw [Multiset.cons_swap i x, Multiset.cons_swap i x, Multiset.cons_swap i x]
    exact (h.field x (i ::ₘ s) (by simp;omega))
  · intro s hs
    unfold step
    rw [Multiset.cons_swap i e, Multiset.cons_swap i e]
    exact h.top _ (by simp; omega)
  · intro s hs
    have g (x y z : I) : step m i (x ::ₘ y ::ₘ z ::ₘ s) = m (x ::ₘ y ::ₘ z ::ₘ i ::ₘ s) := by
      unfold step
      exact congrArg m ((Multiset.cons_swap i x _).trans
        (congrArg (Multiset.cons x) ((Multiset.cons_swap i y _).trans
         (congrArg (Multiset.cons y) (Multiset.cons_swap i z s)))))
    have v (x : I) : step m i (x ::ₘ s) = m (x ::ₘ i ::ₘ s) := congrArg m (Multiset.cons_swap ..)
    unfold j; simp only [g,v]
    exact h.cubic _ (by simp;omega)

def value (m : M) : Test I :=
  (Finsupp.linearCombination K (fun s : I →₀ ℕ => m s.toMultiset)).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

lemma onMono (m : M) (s : I →₀ ℕ) (z : K) :
    value m (monomial s z) = z * m s.toMultiset := by
  change Finsupp.linearCombination K (fun u : I →₀ ℕ => m u.toMultiset)
    (Finsupp.single s z) = _
  rw [Finsupp.linearCombination_single];rfl

lemma join (i : I) (s : I →₀ ℕ) (z : K) :
    (X i : P I) * monomial s z = monomial (Finsupp.single i 1 + s) z := by
  rw [monomial_single_add,pow_one]

lemma valueOne (m : M) : value m 1 = m 0 := by
  rw [MvPolynomial.one_def,onMono,Finsupp.toMultiset_zero,one_mul]
lemma valueX (m : M) (i : I) (p : P I) :
    value m (X i*p) = value (step m i) p := by
  rw [p.as_sum,Finset.mul_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [join,onMono,onMono]
  simp only [Finsupp.toMultiset_add,Finsupp.toMultiset_single,one_nsmul]
  rfl

lemma agree {m u : M} (g : ∀ s, Multiset.card s ≤ 5 → u s = m s)
    (p : P I) (hp : p.totalDegree < 6) : value u p = value m p := by
  rw [p.as_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [onMono,onMono,g]
  rw [Finsupp.card_toMultiset]; exact (le_totalDegree hs).trans (by omega)

def colJ : P I := J5 (X a) (X b) (X c) (X d) (X e)
def localSystem : Set (P I) :=
  {p | (∃ i, p=F (X i)) ∨ p=H (X e) ∨ p=colJ}

lemma valueVar (m : M) (i : I) : value m (X i) = m (i ::ₘ 0) := by
  simpa only [mul_one,step,valueOne] using valueX m i 1

lemma valueJ (m : M) : value m colJ = j m 0 := by
  rw [show colJ =
    X c*(X c*X e)+X b*(X d*X d)-X a*(X c*X c)-X b*(X b*X d)
      +X a*(X a*X c)+X a*(X b*X b)-X a*(X a*X b)-X e-X c by
        unfold colJ J5 R5 T Q;ring]
  simp only [map_add,map_sub,valueX,valueVar,j,step]


lemma valueH (m : M) (i : I) : value m (H (X i)) = m (i ::ₘ i ::ₘ 0)-m 0 := by
  simp only [H,pow_two,map_sub,valueX,valueVar,valueOne,step]

lemma killsInput {m : M} (h : Ok m 3) (p) (hp : p ∈ localSystem) : value m p=0 := by
  rcases hp with ⟨i,rfl⟩|rfl|rfl
  · rw [show F (X i : P I)=X i*(X i*X i)-X i by unfold F;ring]
    simp only [map_sub,valueX,valueVar,step]
    exact sub_eq_zero.mpr (h.field _ _ (by simp))
  · rw [valueH];exact sub_eq_zero.mpr (h.top _ (by simp))
  · rw [valueJ];exact h.cubic _ (by simp)

theorem localUpper : PC3Derivable localSystem 7 (H (X b)) := by
  have l (i : I) : Low (X i : P I) := by unfold Low; simp
  have fl (i : I) : Dv localSystem 7 (F (X i)) :=
    .ax (Or.inl ⟨i,rfl⟩) ((ff (l i)).trans (by decide))
  apply force5 (l a) (l b) (l c) (l d) (l e) (fl _) (fl _) (fl _)
  · exact .ax (Or.inr (Or.inl rfl)) ((hh (l e)).trans (by decide))
  · have dt : (T (X a) (X c) (X e) : P I).totalDegree ≤ 3 :=
      db (dp (dp ((l c).trans (by decide)) (dm (qq (l c)) (l e))) (dm (ds (l c)) (l a))) (dm (l c) (ds (l a)))
    have dr : (R5 (X a) (X b) (X d) : P I).totalDegree ≤ 2 :=
      db (dp (db (ds (l d)) (dm (l b) (l d))) (dm (l a) (l b))) (ds (l a))
    exact .ax (Or.inr (Or.inr rfl)) ((db (dm (l b) dr) dt).trans (by decide))

end Sect210.Grid
end
