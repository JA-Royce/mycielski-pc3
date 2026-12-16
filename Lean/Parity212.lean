import Steps212

/-! Two multiplications at a time. For odd budget d+2, all dynamic odd consequences
    can be generated from odd inputs and X times even inputs, feeding back only
    lines of degree at most d. No flatness assumption. -/
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211
noncomputable section
namespace Sect212
set_option maxHeartbeats 1500000
variable {V : Type} {F : Set (P V)} {d b : ℕ} {p q : P V}

def Par (p : P V) (b : ℕ) : Prop :=
  ∀ m ∈ p.support, m.toMultiset.card % 2 = b

lemma zpar (b) : Par (0:P V) b := by simp [Par]
lemma Par.add (a : Par p b) (c : Par q b) : Par (p+q) b := by
  classical
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h|h
  · exact a m h
  · exact c m h

lemma Par.sub (a : Par p b) (c : Par q b) : Par (p-q) b := by
  simpa [sub_eq_add_neg] using (a.add (b:=b) (show Par ((-1:K) • q) b from
    fun m h => c m (support_smul h)))

lemma Par.scale (a : Par p b) (c : K) : Par (c • p) b :=
  fun m h => a m (support_smul h)

lemma Par.shift (a : Par p b) (x : V) : Par (X x*p) (1-b) := by
  intro m h
  rw [support_X_mul] at h
  obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp h
  change (Finsupp.single x 1 + t).toMultiset.card%2=1-b
  have z := a t ht
  rw [Finsupp.toMultiset_add,Finsupp.toMultiset_single,one_nsmul,Multiset.card_add,
    Multiset.card_singleton]
  omega

lemma xp (x : V) (s : ℕ) : Par (X x^s : P V) (s%2) := by
  intro m h
  rw [support_X_pow,Finset.mem_singleton] at h
  subst m;simp [Finsupp.toMultiset_single]

lemma edgePar (x y : V) : Par (H (X x-X y) : P V) 0 := by
  have a : Par (X x-X y : P V) 1 :=
    (show Par (X x : P V) 1 by simpa using xp x 1).sub (by simpa using xp y 1)
  have c : Par (1:P V) 0 := by simpa using xp x 0
  rw [H,pow_two,sub_mul]
  exact ((a.shift x).sub (a.shift y)).sub c

def SplitInput (F : Set (P V)) := ∀ p ∈ F, Par p 0 ∨ Par p 1

lemma colorParity (G : SimpleGraph V) : SplitInput (color3System G) := by
  rintro _ (⟨x,rfl⟩|⟨x,y,_,rfl⟩)
  · exact .inr ((xp x 3).sub (by simpa using xp x 1))
  · exact .inl (edgePar x y)

lemma parBound (a : Par p b) (h : p.totalDegree ≤ d+1) (ne : (d+1)%2 ≠ b) :
    p.totalDegree ≤ d := by
  rw [totalDegree_eq] at h ⊢
  apply Finset.sup_le
  intro m hm
  have t := a m hm
  have z := (Finset.le_sup (f:=fun u : V →₀ ℕ => u.toMultiset.card) hm).trans h
  change m.toMultiset.card ≤ d
  change m.toMultiset.card ≤ d+1 at z
  omega

lemma disjointDeg (a : Par p 0) (c : Par q 1) : q.totalDegree ≤ (p+q).totalDegree := by
  rw [totalDegree_eq q]
  apply Finset.sup_le
  intro m h
  rw [totalDegree_eq (p+q)]
  suffices hx : m ∈ (p+q).support from Finset.le_sup (f := fun k : V →₀ ℕ => k.toMultiset.card) hx
  have u : m ∉ p.support := fun t => zero_ne_one ((a m t).symm.trans (c m h))
  rw [MvPolynomial.mem_support_iff] at h u ⊢
  have eq : (p+q).coeff m=p.coeff m+q.coeff m := rfl
  rw [eq,not_not.mp u,zero_add]
  exact h

lemma pureZero (a : Par p 0) (c : Par p 1) : p=0 := by
  by_contra t
  have nz : p.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simpa using t)
  obtain ⟨m,h⟩ := nz
  exact zero_ne_one ((a m h).symm.trans (c m h))

inductive OddLine (F : Set (P V)) (d : ℕ) : P V → Prop where
  | input {p : P V} : p ∈ F → Par p 1 → p.totalDegree ≤ d+2 → OddLine F d p
  | first (i : V) {p : P V} : p ∈ F → Par p 0 → p.totalDegree ≤ d+1 → OddLine F d (X i*p)
  | zero : OddLine F d 0
  | add {p q : P V} : OddLine F d p → OddLine F d q → OddLine F d (p+q)
  | scale (c : K) {p : P V} : OddLine F d p → OddLine F d (c • p)
  | feed (i j : V) {p : P V} : OddLine F d p → p.totalDegree ≤ d →
      OddLine F d (X i*(X j*p))

inductive EvenLine (F : Set (P V)) (d : ℕ) : P V → Prop where
  | input {p : P V} : p ∈ F → Par p 0 → p.totalDegree ≤ d+1 → EvenLine F d p
  | zero : EvenLine F d 0
  | add {p q : P V} : EvenLine F d p → EvenLine F d q → EvenLine F d (p+q)
  | scale (c : K) {p : P V} : EvenLine F d p → EvenLine F d (c • p)
  | feed (j : V) {p : P V} : OddLine F d p → p.totalDegree ≤ d → EvenLine F d (X j*p)

lemma xpDeg (x : V) (p : P V) : (X x*p).totalDegree ≤ p.totalDegree+1 :=
  (totalDegree_mul ..).trans (by rw [totalDegree_X,Nat.add_comm])

lemma OddLine.sound (a : OddLine F d p) : Par p 1 ∧ Dv F (d+2) p := by
  induction a with
  | input m v l => exact ⟨v,.ax m l⟩
  | @first i p m v l =>
    exact ⟨v.shift i,PC3Derivable.mulX i (.ax m (by omega)) ((xpDeg i p).trans (by omega))⟩
  | zero => exact ⟨zpar 1,.zero⟩
  | add _ _ a c => exact ⟨a.1.add c.1,a.2.add c.2⟩
  | scale r _ a => exact ⟨a.1.scale r,a.2.smul r⟩
  | @feed i j p _ l a =>
    have t := xpDeg j p
    exact ⟨(a.1.shift j).shift i,(a.2.mulX j (by omega)).mulX i
      ((xpDeg i _).trans (by omega))⟩

lemma EvenLine.sound (a : EvenLine F d p) : Par p 0 ∧ Dv F (d+2) p := by
  induction a with
  | input m v l => exact ⟨v,.ax m (by omega)⟩
  | zero => exact ⟨zpar 0,.zero⟩
  | add _ _ a c => exact ⟨a.1.add c.1,a.2.add c.2⟩
  | scale r _ a => exact ⟨a.1.scale r,a.2.smul r⟩
  | @feed j p h l =>
    exact ⟨h.sound.1.shift j,h.sound.2.mulX j ((xpDeg j p).trans (by omega))⟩

lemma EvenLine.next (a : EvenLine F d p) (i : V) : OddLine F d (X i*p) := by
  induction a with
  | input m v l => exact .first i m v l
  | zero => rw [mul_zero];exact .zero
  | add _ _ u v => rw [mul_add];exact .add u v
  | scale r _ u => rw [mul_smul_comm];exact .scale r u
  | feed j h l => exact .feed i j h l

theorem splitDerivation (f : SplitInput F) (o : d%2=1) (h : Dv F (d+2) p) :
    ∃ e u : P V, EvenLine F d e ∧ OddLine F d u ∧ p=e+u := by
  induction h with
  | ax m b =>
    rcases f _ m with a|a
    · exact ⟨_,0,.input m a (parBound a b (by omega)),.zero,(add_zero _).symm⟩
    · exact ⟨0,_,.zero,.input m a b,(zero_add _).symm⟩
  | zero => exact ⟨0,0,.zero,.zero,(add_zero _).symm⟩
  | add _ _ a b =>
    obtain ⟨e,u,v,w,rfl⟩ := a
    obtain ⟨g,t,z,y,rfl⟩ := b
    exact ⟨_,_,v.add z,w.add y,by ring⟩
  | smul c _ a =>
    obtain ⟨e,u,v,w,rfl⟩ := a
    exact ⟨_,_,v.scale c,w.scale c,smul_add ..⟩
  | @mulX i p _ l a =>
    by_cases z : p=0
    · exact ⟨0,0,.zero,.zero,by simp [z]⟩
    have b := deg_of_mulX i z
    obtain ⟨e,u,v,w,rfl⟩ := a
    have t := disjointDeg v.sound.1 w.sound.1
    have g := parBound (d:=d) w.sound.1 (by omega) (by omega)
    exact ⟨_,_,.feed i w g,v.next i,by ring⟩

theorem oddIff (f : SplitInput F) (o : d%2=1) (a : Par p 1) :
    Dv F (d+2) p ↔ OddLine F d p := by
  refine ⟨fun h => ?_,fun h => h.sound.2⟩
  obtain ⟨e,u,v,w,rfl⟩ := splitDerivation f o h
  have b := a.sub w.sound.1
  rw [add_sub_cancel_right] at b
  rwa [pureZero v.sound.1 b,zero_add]

theorem sevenOdd {G : SimpleGraph V} (a : Par p 1) :
    Dv (color3System G) 7 p ↔ OddLine (color3System G) 5 p :=
  oddIff (colorParity _) (by decide) a

theorem refuteIff (f : SplitInput F) (o : d%2=1) (v : V) :
    PC3Refutable F (d+2) ↔ EvenLine F d 1 := by
  refine ⟨fun h => ?_,fun h => h.sound.2⟩
  obtain ⟨e,u,a,b,t⟩ := splitDerivation f o h
  have c : Par (1:P V) 0 := by simpa using xp v 0
  have z := c.sub a.sound.1
  rw [t,add_sub_cancel_left] at z
  rw [t,pureZero z b.sound.1,add_zero]
  exact a

#check splitDerivation
#print axioms splitDerivation
#check oddIff
#print axioms oddIff
#check sevenOdd
#print axioms sevenOdd
#check refuteIff
#print axioms refuteIff
end Sect212
end
