import Bridge211
import Cycle211
/-! Section 212. Reduction of full graph targets and the augmented sign system. -/
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211
noncomputable section
namespace Sect212
set_option maxHeartbeats 1600000
variable {V : Type} {A : Set (P V)} {d b j k r t m : ℕ} {w x p : P V}
  {S : List (P V)} {a : ℕ → P V} {g g' : ℕ → Groups V}

/-- The cubic Frobenius on a repeated elementary-symmetric list. -/
lemma triple (u : K) (T : List K) (i : ℕ) :
    el (u::u::u::T) (i+3) = el T (i+3) + u^3*el T i := by
  have th : (3:K)=0 := by decide
  simp only [el]
  linear_combination (u * el T (i+2) + u^2*el T (i+1)) * th

lemma repeat3 (u : K) (m i : ℕ) :
    el (List.replicate (3*m) u) (3*i) = el (List.replicate m (u^3)) i := by
  induction m generalizing i with
  | zero =>
    cases i with
    | zero => simp
    | succ i => rw [Nat.mul_succ];simp [el]
  | succ m ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.mul_succ,Nat.mul_succ,List.replicate_succ,List.replicate_succ,
        List.replicate_succ,triple,← Nat.mul_succ,ih,ih,List.replicate_succ,el]

lemma repeatOne (u : K) (n : ℕ) : el (List.replicate n u) 1 = (n:K)*u := by
  induction n with
  | zero => simp [el]
  | succ m ih =>
    rw [List.replicate_succ,el,el0,ih,Nat.cast_succ];ring

lemma oddCoeff (u : K) (ne : u ≠ 0) (odd : m%2=1) (np : ∀ n : ℕ, m ≠ 3^n) :
    ∃ i : ℕ, i%2=1 ∧ 3*i ≤ m ∧ el (List.replicate m u) i ≠ 0 := by
  induction m using Nat.strong_induction_on generalizing u with
  | ind m ih =>
    have gt : 3 ≤ m := by have z := np 0;rw [pow_zero] at z;omega
    by_cases e : m%3=0
    · have mul : m = 3*(m/3) := by omega
      have step (n : ℕ) : m/3 ≠ 3^n := by
        intro z; apply np (n+1)
        rw [pow_succ,← z];omega
      obtain ⟨i,o,b',f⟩ := ih (m/3) (by omega) (u^3) (pow_ne_zero _ ne) (by omega) step
      refine ⟨3*i,by omega,by omega,?_⟩
      rw [mul,repeat3];exact f
    · refine ⟨1,by decide,gt,?_⟩
      rw [repeatOne]
      refine mul_ne_zero ?_ ne
      intro h'
      have hm := (ZMod.natCast_eq_zero_iff m 3).mp h'
      exact e (Nat.mod_eq_zero_of_dvd hm)

lemma constList {α : Type} (e : α → K) (S : List α) (v : K)
    (f : ∀ x ∈ S, e x=v) : S.map e = List.replicate S.length v := by
  induction S with
  | nil => rfl
  | cons x S ih =>
    rw [List.length_cons,List.replicate_succ,List.map_cons,f x (by simp),
      ih (fun y hy => f y (List.mem_cons_of_mem _ hy))]

theorem lastBlock (s : Signs A d S) (zeroes : OddRows A d w S b)
    (bd : w.totalDegree+b ≤ d) (bl : Block A d w S 1) (bt : 3 ≤ b)
    (odd : S.length%2=1) (cost : S.length ≤ 3*b) (np : ∀ n : ℕ, S.length ≠ 3^n) :
    Dv A d w := by
  classical
  by_contra nq
  obtain ⟨L,e,kL,ne,u⟩ := condition s bl (b:=b) (by omega) bd nq
  cases S with
  | nil => simp at odd
  | cons x T =>
    have val : ∀ z ∈ x::T, e z = e x := by
      intro z mem
      rcases List.mem_cons.mp mem with rfl|mz
      · rfl
      have seq : (x::T).Perm (z::x::T.erase z) :=
        ((List.perm_cons_erase mz).cons x).trans (List.Perm.swap ..)
      have h := kL _ (bl _ (.step seq (.nil _)))
      rw [mul_one] at h
      have lt := (Expr.var (e:=e) (show z ∈ x::T by simp [mz])).sub
        (.var (show x ∈ x::T by simp))
      rw [lt.test u (by omega)] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ne)
    have ex : e x ≠ 0 := by
      intro hx;have := u.1 x (by simp);simp [hx] at this
    obtain ⟨i,o,l,neq⟩ := oddCoeff _ ex odd np
    have p' := kL _ (zeroes i o (by omega))
    rw [(exprEl (List.Subset.refl _) i e).test u (by omega),constList e _ (e x) val] at p'
    exact neq ((mul_eq_zero.mp p').resolve_left ne)

end Sect212
end
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211
noncomputable section
namespace Sect212
set_option maxHeartbeats 1600000
variable {V : Type} {A : Set (P V)} {d b j k r t m : ℕ} {w x p : P V}
  {S : List (P V)} {a : ℕ → P V} {g g' : ℕ → Groups V}

/-- Arbitrary residual size m, with the only exceptions the powers of three. -/
theorem dropExceptPower (s : Signs A d S) (pa : Pair S j p)
    (len : S.length=2*j+m) (od : OddRows A d w S (j+b))
    (bd : w.totalDegree+(j+b) ≤ d) (bl : Block A d w S (j+1))
    (bt : 3 ≤ b) (odd : m%2=1) (cost : m ≤ 3*b) (np : ∀ n : ℕ, m ≠ 3^n) :
    Dv A d (w*p) := by
  induction pa generalizing w with
  | nil B =>
    simp only [mul_zero,zero_add] at len od bd
    rw [mul_one]
    exact lastBlock s od bd bl bt (by rw [len];exact odd) (by omega)
      (by rw [len];exact np)
  | @step B B' x y v j seq part ih =>
    have sg := s.restrict seq.symm.subset
    have sd := sg.restrict (show B' ⊆ x::y::B' from fun _ mr =>
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mr))
    have lo := lowSub (sg x (by simp)).1 (sg y (by simp)).1
    have l := seq.length_eq
    simp only [List.length_cons] at l
    have z := bmul (le_refl w.totalDegree) lo
    rw [← mul_assoc]
    refine ih sd (by omega) ?_ (by omega) ?_
    · refine peel s ?_ seq (by omega)
      rw [show j+b+1=j+1+b by omega];exact od
    · intro q pq;rw [mul_assoc];exact bl _ (.step seq pq)

lemma noMidPower {n : ℕ} (lt : 3^n < m) (gt : m < 3*3^n) :
    ∀ i : ℕ, m ≠ 3^i := by
  intro i z
  by_cases e : i ≤ n
  · have v := Nat.pow_le_pow_right (show 0 < 3 by decide) e
    omega
  · have v := Nat.pow_le_pow_right (show 0 < 3 by decide) (show n+1 ≤ i by omega)
    rw [pow_succ] at v;omega

def Gap (r j : ℕ) : Prop :=
  ∃ n : ℕ, 2*j+3^n=2*r+1 ∧ 3 ≤ 3^n ∧ 3^n ≤ 2*r+1-2*(r/2) ∧
    2*r+1-2*(r/2) < 3*3^n

theorem powerCriterion (st : Strip A (r+1) k r a g g') (ok : k%2=1)
    (hr : 2 ≤ r) (gj : Gap r j) :
    PC3Refutable A (r+1) ↔ ∀ i, Block A (r+1) 1 (cycle a g i) j := by
  obtain ⟨n,nj,ge,lo,hi⟩ := gj
  constructor
  · intro ref i p pa
    obtain ⟨_,fp⟩ := exprPair (List.Subset.refl _) pa (fun _ => 0)
    have l := fp.deg (st.signs i)
    rw [mul_comm];exact times (show Dv A (r+1) 1 from ref) p (by simp;omega)
  · intro allb
    have step (t : ℕ) (le : r/2 ≤ t) (lt : t < j)
        (upper : ∀ i, Block A (r+1) 1 (cycle a g i) (t+1)) :
        ∀ i, Block A (r+1) 1 (cycle a g i) t := by
      intro i p pa
      refine dropExceptPower (m:=2*r+1-2*t) (b:=r+1-t) (st.signs i) pa
        (by rw [cycle,List.length_cons,st.len];omega) ?_ (by simp;omega) (upper i)
        (by omega) (by omega) (by omega) (noMidPower (n:=n) (by omega) (by omega))
      rw [show t+(r+1-t)=r+1 by omega]
      exact st.rows ok i
    have loop (b t : ℕ) (eq : b+t=j) (le : r/2 ≤ t) :
        ∀ i, Block A (r+1) 1 (cycle a g i) t := by
      induction b generalizing t with
      | zero => rw [show t=j by omega];exact allb
      | succ b ih => exact step t le (by omega) (ih (t+1) (by omega) (by omega))
    have g0 := loop (j-r/2) (r/2) (by omega) le_rfl
    have u : r/2-1+1=r/2 := by omega
    apply st.short (j:=r/2-1) ok (by omega)
    rw [u];exact g0

lemma powRange (s : ℕ) (h : 3 ≤ s) :
    ∃ n : ℕ, 3 ≤ 3^n ∧ 3^n ≤ s ∧ s < 3*3^n := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases small : s<9
    · exact ⟨1,by decide,by simpa using h,by simpa using small⟩
    obtain ⟨n,u,v,z⟩ := ih (s/3) (by omega) (by omega)
    refine ⟨n+1,?_,?_,?_⟩ <;> rw [pow_succ] <;> omega

lemma gapExists (r : ℕ) (h : 2 ≤ r) : ∃ j, Gap r j := by
  obtain ⟨n,u,v,z⟩ := powRange (2*r+1-2*(r/2)) (by omega)
  have odd : 3^n%2=1 := by
    clear u v z
    induction n with
    | zero => rfl
    | succ i ih => rw [pow_succ];omega
  exact ⟨(2*r+1-3^n)/2,n,by omega,u,v,z⟩

theorem allTargets (k r : ℕ) (hk : 3 ≤ k) (ok : k%2=1) (hr : 2 ≤ r) :
    let V := Fin (r*k+1)
    let A := color3System (genMycielski k r)
    ∃ (j : ℕ) (a : ℕ → P V) (g g' : ℕ → Groups V),
      Gap r j ∧ Strip A (r+1) k r a g g' ∧
      ((¬ PC3Refutable A (r+1)) ↔ ∃ (i : ℕ) (p : P V) (L : Test V),
        Pair (cycle a g i) j p ∧ Kills A (r+1) L ∧ L p = 1) := by
  dsimp only
  cases r with
  | zero => omega
  | succ n =>
    obtain ⟨j,hj⟩ := gapExists (n+1) hr
    obtain ⟨_,u,v⟩ := build k n (n+1+1) hk (by omega)
    have st := walkStrip u v
    refine ⟨_,_,_,_,hj,st,?_⟩
    rw [powerCriterion st ok hr hj]
    constructor
    · intro nr
      by_contra h'
      apply nr
      intro i p pa
      rw [one_mul]
      by_contra no
      let E := space (color3System (genMycielski k (n+1))) (n+1+1)
      obtain ⟨L,q,gp⟩ := LinearMap.exists_extend_of_notMem (K:=K) (V:=P (Fin ((n+1)*k+1)))
        (p:=E) (v:=p) (V':=K) (0 : E →ₗ[K] K) (show p ∉ E from no) 1
      exact h' ⟨i,p,L,pa,fun _ hp => DFunLike.congr_fun q ⟨_,hp⟩,gp⟩
    · rintro ⟨i,p,L,pa,kill,val⟩ ref
      have z := kill _ (ref i p pa)
      rw [one_mul,val] at z
      exact one_ne_zero z

end Sect212
end
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211 Finset
noncomputable section
namespace Sect212
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {I : Type} [DecidableEq I] {U A B R : Finset I} {x : I} {d k n s t : ℕ} {f g : Finset I → K}

abbrev Tab (I : Type) := Finset I → K

def level (U : Finset I) (s : ℕ) (f : Tab I) := ∑ A ∈ powersetCard s U, f A

def shift (f : Tab I) (x : I) : Tab I := fun A => f (insert x A)
def avoid (f : Tab I) (x : I) : Tab I := fun A => f A - f (insert x A)

def Mass (U : Finset I) (k d : ℕ) (f : Tab I) : Prop :=
  ∀ A ⊆ U, ∀ t : ℕ, A.card+t ≤ d →
    level (U \ A) t (fun T => f (A ∪ T)) = ((k-A.card).choose t : K)*f A

lemma levelIns (hx : x ∉ U) (f : Tab I) (s : ℕ) :
    level (insert x U) (s+1) f = level U (s+1) f + level U s (shift f x) := by
  unfold level
  rw [powersetCard_succ_insert hx,sum_union,sum_image]
  · rfl
  · intro A hA B hB eq
    have a : x ∉ A := fun m => hx ((mem_powersetCard.mp hA).1 m)
    have b : x ∉ B := fun m => hx ((mem_powersetCard.mp hB).1 m)
    simpa only [erase_insert a,erase_insert b] using congrArg (fun C : Finset I => C.erase x) eq
  · rw [Finset.disjoint_left]
    intro A hA hB
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hB
    exact hx ((mem_powersetCard.mp hA).1 (mem_insert_self _ _))

@[simp] lemma level0 (U : Finset I) (f : Tab I) : level U 0 f = f ∅ := by
  simp [level]
lemma levelSub (U : Finset I) (s : ℕ) (f g : Tab I) :
    level U s (fun A => f A-g A) = level U s f - level U s g :=
  sum_sub_distrib ..
lemma levelScale (U : Finset I) (s : ℕ) (c : K) (f : Tab I) :
    level U s (fun A => c*f A) = c*level U s f :=
  (mul_sum ..).symm
lemma levelCong (eq : ∀ A ⊆ U, A.card=s → f A = g A) :
    level U s f = level U s g :=
  sum_congr rfl fun _ h => eq _ (mem_powersetCard.mp h).1 (mem_powersetCard.mp h).2

lemma cardMore (h : B ⊆ U \ A) (v : B.card=t) : (A ∪ B).card=A.card+t := by
  rw [card_union_of_disjoint _ ,v]
  rw [Finset.disjoint_left]
  intro i hA hB;exact (mem_sdiff.mp (h hB)).2 hA

lemma more (h : A ⊆ U) (g' : B ⊆ U \ A) : A ∪ B ⊆ U :=
  union_subset h (fun _ m => (mem_sdiff.mp (g' m)).1)

lemma mass0 (U : Finset I) (k : ℕ) (f : Tab I) : Mass U k 0 f := by
  intro A _ t z
  have tt : t=0 := by omega
  subst t;simp

lemma miss (hx : x ∉ U) (a : A ⊆ U) : x ∉ A := fun h => hx (a h)

lemma splitLevel (hx : x ∉ U) (a : A ⊆ U) (f : Tab I) (s : ℕ) :
    level (insert x U \ A) (s+1) (fun T => f (A ∪ T)) =
      level (U \ A) (s+1) (fun T => f (A ∪ T)) +
      level (U \ A) s (fun T => shift f x (A ∪ T)) := by
  have e : insert x U \ A = insert x (U \ A) := by
    ext t; by_cases z : t=x
    · subst t; simp [miss hx a]
    · simp [z]
  rw [e,levelIns (show x ∉ U \ A from fun h => hx (mem_sdiff.mp h).1)]
  unfold shift; simp only [union_insert]

lemma massOne (hx : x ∉ U) (p : Mass (insert x U) (k+1) (d+1) f) :
    Mass U k d (shift f x) := by
  intro A ha i hi
  have e := p (insert x A) (insert_subset_insert x ha) i
    (by rw [card_insert_of_notMem (miss hx ha)];omega)
  have sub : insert x U \ insert x A = U \ A := by
    ext y;by_cases h : y=x
    · subst y;simp [hx]
    · simp [h]
  rw [sub, card_insert_of_notMem (miss hx ha),Nat.add_sub_add_right] at e
  simpa only [shift,insert_union] using e

lemma massZero (hx : x ∉ U) (p : Mass (insert x U) (k+1) d f)
    (q : Mass U k d g) (agree : ∀ A ⊆ U, A.card<d → g A=shift f x A)
    (bd : d ≤ k+1) : Mass U (k+1) d (f-g) := by
  intro A ha i hi
  cases i with
  | zero => simp
  | succ i =>
    have r := p A (Subset.trans ha (subset_insert x U)) (i+1) hi
    rw [splitLevel hx ha] at r
    have ag : level (U \ A) i (fun T => shift f x (A ∪ T)) =
        level (U \ A) i (fun T => g (A ∪ T)) := by
      apply levelCong; intro B hB hb
      exact (agree _ (more ha hB) (by rw [cardMore hB hb];omega)).symm
    rw [ag,q A ha i (by omega)] at r
    simp only [Pi.sub_apply,levelSub]
    rw [q A ha (i+1) hi,eq_sub_iff_add_eq.mpr r,
      show k+1-A.card=k-A.card+1 by omega,Nat.choose_succ_succ,Nat.cast_add]
    ring

end Sect212
end
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211 Finset
noncomputable section
namespace Sect212
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {I : Type} [DecidableEq I] {U A B R : Finset I} {x : I} {d k n s t : ℕ} {f g : Finset I → K}

def revMass (f : Tab I) (A : Finset I) : K :=
    ∑ B ∈ A.powerset, (-1:K)^B.card * f B

lemma revInsert (f : Tab I) (h : x ∉ A) :
    revMass f (insert x A) = revMass (avoid f x) A := by
  unfold revMass
  rw [powerset_insert,sum_union,sum_image]
  · rw [← sum_add_distrib]
    apply sum_congr rfl;intro B hB
    rw [card_insert_of_notMem (miss h (mem_powerset.mp hB)),pow_succ]
    unfold avoid;ring
  · intro B hB C hC eq
    have b := miss h (mem_powerset.mp hB)
    have c := miss h (mem_powerset.mp hC)
    simpa only [erase_insert b,erase_insert c] using congrArg (fun D : Finset I => D.erase x) eq
  · rw [Finset.disjoint_left]
    intro B hB hC
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hC
    exact h ((mem_powerset.mp hB) (mem_insert_self _ _))

lemma revSub (f g : Tab I) (A : Finset I) :
    revMass (f-g) A = revMass f A - revMass g A := by
  simp only [revMass,Pi.sub_apply,mul_sub,sum_sub_distrib]

lemma Mass.less (p : Mass U k d f) (v : s ≤ d) : Mass U k s f :=
  fun A e i hi => p A e i (by omega)

lemma Mass.sub (p : Mass U k d f) (q : Mass U k d g) : Mass U k d (f-g) := by
  intro A e i hi
  simp only [Pi.sub_apply,levelSub,p A e i hi,q A e i hi,mul_sub]

lemma zeroChoice (k d : ℕ) (a : K) (pos : 0 < d)
    (h : ∀ i ≤ d, (((k+d).choose i:K))*a = (k.choose i:K)*a) : a=0 := by
  induction k with
  | zero =>
    have e := h d le_rfl
    simpa [Nat.choose_eq_zero_of_lt pos] using e
  | succ k ih =>
    apply ih
    intro i hi
    induction i with
    | zero => simp
    | succ i u =>
      have w := h (i+1) hi
      rw [show k+1+d=k+d+1 by omega,Nat.choose_succ_succ,Nat.choose_succ_succ,Nat.cast_add,
        Nat.cast_add,add_mul,add_mul,u (by omega)] at w
      exact add_left_cancel w

/-- On the boundary N=k+d, specifying the all-zero moments on d-sets
    determines all moments below degree d. No modular division is used. -/
lemma boundaryZero (p : Mass U k d f) (size : U.card=k+d) (bd : d ≤ k)
    (z : ∀ B ⊆ U, B.card=d → revMass f B=0) :
    ∀ A ⊆ U, A.card ≤ d → f A=0 := by
  induction d generalizing U f with
  | zero =>
    intro A _ le
    have t' : A=∅ := card_eq_zero.mp (by omega)
    subst A;simpa [revMass] using z ∅ (empty_subset _) rfl
  | succ d ih =>
    have one (x : I) (hx : x ∈ U) (A : Finset I) (a : A ⊆ U.erase x) (le : A.card ≤ d) :
        f A=f (insert x A) := by
      have hu : x ∉ U.erase x := notMem_erase x U
      have r : Mass (insert x (U.erase x)) (k-1+1) (d+1) f := by
        rw [insert_erase hx,show k-1+1=k by omega];exact p
      have q := massZero hu (r.less (show d≤d+1 by omega)) (massOne hu r)
        (fun _ _ _ => rfl) (by omega)
      rw [show k-1+1=k by omega] at q
      have z' (B : Finset I) (b : B ⊆ U.erase x) (e : B.card=d) :
          revMass (avoid f x) B=0 := by
        rw [← revInsert f (miss hu b)]
        exact z _ (insert_subset hx (Subset.trans b (erase_subset ..)))
          (by rw [card_insert_of_notMem (miss hu b),e])
      have t' := ih (f:=avoid f x) q
        (by rw [card_erase_of_mem hx];omega) (by omega) z' A a le
      exact sub_eq_zero.mp t'
    have all (A : Finset I) (hA : A ⊆ U) (e : A.card≤d+1) : f A=f ∅ := by
      induction A using Finset.induction_on with
      | empty => rfl
      | @insert x A hx ih' =>
        obtain ⟨hxU,s⟩ := insert_subset_iff.mp hA
        rw [card_insert_of_notMem hx] at e
        have v : A ⊆ U.erase x := fun i hi =>
          mem_erase.mpr ⟨fun eq => hx (eq ▸ hi),s hi⟩
        exact (one x hxU A v (by omega)).symm.trans (ih' s (by omega))
    have empty : f ∅=0 := by
      apply zeroChoice k (d+1) _ (by omega)
      intro i hi
      have q := p ∅ (empty_subset _) i (by simpa using hi)
      simp only [sdiff_empty,empty_union,card_empty,Nat.sub_zero] at q
      have h : level U i f=level U i (fun _ => f ∅) :=
        levelCong (fun B hB e => all B hB (by omega))
      rw [h] at q
      simpa only [level,sum_const,card_powersetCard,size,nsmul_eq_mul] using q
    exact fun A s e => (all A s e).trans empty

end Sect212
end
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211 Finset
noncomputable section
namespace Sect212
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {I : Type} [DecidableEq I] {U A B R : Finset I} {x : I} {d k n s t : ℕ} {f g : Finset I → K}

def atom (B : Finset I) : Tab I := fun A => if A ⊆ B then 1 else 0

lemma atomMass (e : B ⊆ U) (sz : B.card=k) (d : ℕ) : Mass U k d (atom B) := by
  intro A _ i _
  by_cases a : A ⊆ B
  · have sq : powersetCard i (B \ A) ⊆ powersetCard i (U \ A) := by
      intro T hT
      obtain ⟨s,v⟩ := mem_powersetCard.mp hT
      exact mem_powersetCard.mpr ⟨fun y m => by
        obtain ⟨b,c⟩ := mem_sdiff.mp (s m)
        exact mem_sdiff.mpr ⟨e b,c⟩,v⟩
    have v : level (U \ A) i (fun T => atom B (A ∪ T)) =
        level (B \ A) i (fun _ => (1:K)) := by
      unfold level; symm
      refine Eq.trans (b:=∑ T ∈ powersetCard i (B \ A), atom B (A ∪ T)) ?_ ?_
      · apply sum_congr rfl;intro T hT
        have a' := more a (mem_powersetCard.mp hT).1
        simp [atom,a']
      · refine sum_subset sq ?_
        intro T hT m
        obtain ⟨s,c⟩ := mem_powersetCard.mp hT
        have z : ¬ A ∪ T ⊆ B := by
          intro t'
          apply m;apply mem_powersetCard.mpr
          exact ⟨fun y my => mem_sdiff.mpr ⟨t' (mem_union_right _ my),
            (mem_sdiff.mp (s my)).2⟩,c⟩
        simp [atom,z]
    rw [v]
    simp [level,card_powersetCard,card_sdiff_of_subset a,sz,atom,a]
  · have z (T : Finset I) : ¬ A ∪ T ⊆ B :=
      fun t' => a (Subset.trans subset_union_left t')
    simp [level,atom,z,a]

lemma atomRev (A B : Finset I) :
    revMass (atom B) A = if Disjoint A B then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp [revMass,atom]
  | @insert x A hx ih =>
    rw [revInsert _ hx]
    by_cases e : x ∈ B
    · have z : avoid (atom B) x = 0 := by
        funext T;simp [avoid,atom,insert_subset_iff,e]
      simp [z,revMass,disjoint_insert_left,e]
    · have z : avoid (atom B) x = atom B := by
        funext T;simp [avoid,atom,insert_subset_iff,e]
      rw [z,ih];simp [disjoint_insert_left,e]

def model (U : Finset I) (k : ℕ) (f : Tab I) : Tab I :=
  fun A => ∑ J ∈ powersetCard k U, revMass f (U \ J) * atom J A

lemma modelMass (U : Finset I) (k d : ℕ) (f : Tab I) : Mass U k d (model U k f) := by
  intro A ha i hi
  simp only [model,level]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro J hj
  obtain ⟨h,v⟩ := mem_powersetCard.mp hj
  rw [← mul_sum]
  have z := atomMass h v d A ha i hi
  unfold level at z
  rw [z];ring

lemma modelRev (h : U.card=k+d) (a : A ⊆ U) (c : A.card=d) (f : Tab I) :
    revMass (model U k f) A = revMass f A := by
  have g : revMass (model U k f) A =
      ∑ J ∈ powersetCard k U, revMass f (U \ J) * revMass (atom J) A := by
    simp only [revMass,model,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro J _
    apply sum_congr rfl
    intro T _
    ring
  rw [g,sum_eq_single (U \ A)]
  · have u : U \ (U \ A) = A := by
      ext y; simp only [mem_sdiff]
      constructor
      · intro z;exact by_contra fun ny => z.2 ⟨z.1,ny⟩
      · intro z;exact ⟨a z,fun t' => t'.2 z⟩
    have dis : Disjoint A (U \ A) := Finset.disjoint_left.mpr
      fun _ m v => (mem_sdiff.mp v).2 m
    rw [u,atomRev,ite_eq_left dis,mul_one]
  · intro J hJ ne
    obtain ⟨j,l⟩ := mem_powersetCard.mp hJ
    have z : ¬Disjoint A J := by
      intro dj
      have sub : J ⊆ U \ A := fun x m =>
        mem_sdiff.mpr ⟨j m,fun v => Finset.disjoint_left.mp dj v m⟩
      exact ne (eq_of_subset_of_card_le sub (by rw [card_sdiff_of_subset a];omega))
    rw [atomRev,ite_eq_right z,mul_zero]
  · intro bad
    exact (bad (mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset a];omega⟩)).elim

lemma boundaryRepr (p : Mass U k d f) (size : U.card=k+d) (bd : d ≤ k) :
    ∀ A ⊆ U, A.card ≤ d → f A=model U k f A := by
  have z := boundaryZero (p.sub (modelMass U k d f)) size bd (by
    intro A a v
    rw [revSub,modelRev size a v,sub_self])
  intro A a v
  exact sub_eq_zero.mp (z A a v)

end Sect212
end
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211 Finset
noncomputable section
namespace Sect212
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {I : Type} [DecidableEq I] {U A B R : Finset I} {x : I} {d k n s t : ℕ} {f g : Finset I → K}

def inflate (k s : ℕ) (f : Tab I) : Tab I :=
  fun A => ((k-A.card).choose (s-A.card) : K) * f A

lemma inflateMass (p : Mass U k d f) (h : d ≤ s) :
    Mass U s d (inflate k s f) := by
  intro A a i hi
  have q : level (U \ A) i (fun T => inflate k s f (A ∪ T)) =
      level (U \ A) i (fun T => ((k-(A.card+i)).choose (s-(A.card+i)):K) * f (A ∪ T)) := by
    apply levelCong
    intro T s' c
    unfold inflate;rw [cardMore s' c]
  rw [q,levelScale,p A a i hi]
  have t' := Nat.choose_mul (n:=k-A.card) (k:=s-A.card) (s:=i) (by omega)
  unfold inflate
  rw [← Nat.sub_sub,← Nat.sub_sub,← mul_assoc,mul_comm (_:K) (↑((k-A.card).choose i)),
      ← Nat.cast_mul,← t',Nat.cast_mul]
  ring

def paste (d : ℕ) (f g : Tab I) : Tab I :=
  fun A => if A.card ≤ d then f A else g A

lemma massPaste (p : Mass U k d f) (q : Mass U (d+1) (d+1) g)
    (ag : ∀ A ⊆ U, A.card ≤ d → inflate k (d+1) f A=g A) :
    Mass U k (d+1) (paste d f g) := by
  intro A a i hi
  by_cases e : A.card+i ≤ d
  · have v : level (U \ A) i (fun T => paste d f g (A ∪ T)) =
        level (U \ A) i (fun T => f (A ∪ T)) := by
      apply levelCong;intro T sub eq
      exact ite_eq_left (by rw [cardMore sub eq];omega)
    rw [v,p A a i e,paste,ite_eq_left (by omega)]
  cases i with
  | zero => simp
  | succ j =>
    have v : level (U \ A) (j+1) (fun T => paste d f g (A ∪ T)) =
        level (U \ A) (j+1) (fun T => g (A ∪ T)) := by
      apply levelCong;intro T sub eq
      exact ite_eq_right (by rw [cardMore sub eq];omega)
    rw [v,q A a _ hi,← ag A a (by omega),inflate,paste,ite_eq_left (by omega),
        show d+1-A.card=j+1 by omega,Nat.choose_self,Nat.cast_one,one_mul]

def combine (x : I) (g h : Tab I) : Tab I :=
  fun A => if x ∈ A then g (A.erase x) else h A + g A

lemma massCombine (hx : x ∉ U) (p : Mass U k d f) (q : Mass U (k+1) d g)
    (bd : d ≤ k+1) : Mass (insert x U) (k+1) d (combine x f g) := by
  intro A a i hi
  by_cases mem : x ∈ A
  · let B := A.erase x
    have sub : B ⊆ U := by
      intro y m
      exact (mem_insert.mp (a (mem_erase.mp m).2)).resolve_left (mem_erase.mp m).1
    have h : A=insert x B := (insert_erase mem).symm
    rw [h,card_insert_of_notMem (miss hx sub)] at hi ⊢
    have eq : insert x U \ insert x B = U \ B := by
      ext y;by_cases e : y=x
      · subst y;simp [hx]
      · simp [e]
    rw [eq,Nat.add_sub_add_right]
    have v : level (U \ B) i (fun T => combine x f g (insert x B ∪ T)) =
        level (U \ B) i (fun T => f (B ∪ T)) := by
      apply levelCong;intro T e _
      rw [insert_union,combine,ite_eq_left (mem_insert_self ..),
        erase_insert (miss hx (more sub e))]
    rw [v,p B sub i (by omega),combine,ite_eq_left (mem_insert_self ..),erase_insert (miss hx sub)]
  · have sub : A ⊆ U := fun y m => (mem_insert.mp (a m)).resolve_left (fun e => mem (e ▸ m))
    cases i with
    | zero => simp
    | succ i =>
      have v : level (U \ A) (i+1) (fun T => combine x f g (A ∪ T)) =
          level (U \ A) (i+1) (fun T => g (A ∪ T)+f (A ∪ T)) := by
        apply levelCong;intro T e _;exact ite_eq_right (miss hx (more sub e))
      have z : level (U \ A) i (fun T => shift (combine x f g) x (A ∪ T)) =
          level (U \ A) i (fun T => f (A ∪ T)) := by
        apply levelCong;intro T e _
        rw [shift,combine,ite_eq_left (mem_insert_self ..),erase_insert (miss hx (more sub e))]
      have add (U : Finset I) (s : ℕ) (f g : Tab I) :
          level U s (fun T => f T+g T) = level U s f+level U s g := sum_add_distrib
      rw [splitLevel hx sub,v,z,add,q A sub (i+1) hi,p A sub (i+1) hi,p A sub i (by omega),
        combine,ite_eq_right mem,show k+1-A.card=k-A.card+1 by omega,Nat.choose_succ_succ,
        Nat.cast_add]
      ring

/-- Adjacent-order extension of slice moments through the middle dimension. -/
theorem extendMass (p : Mass U k d f) (size : 2*d+1 ≤ U.card) (bk : U.card ≤ k) :
    ∃ g : Tab I, Mass U k (d+1) g ∧ ∀ A ⊆ U, A.card ≤ d → g A=f A := by
  induction U using Finset.induction_on generalizing k d f with
  | empty => simp at size
  | @insert x U hx ih =>
    rw [card_insert_of_notMem hx] at size bk
    by_cases b : U.card=2*d
    · have m := inflateMass p (show d≤d+1 by omega)
      have z := boundaryRepr m (by rw [card_insert_of_notMem hx];omega) (by omega)
      refine ⟨_,massPaste p (modelMass _ _ _ _) z,?_⟩
      intro A _ a; exact ite_eq_left a
    have k' : k-1+1=k := by omega
    rw [← k'] at p
    have old : ∃ g : Tab I, Mass U (k-1) d g ∧
        ∀ A ⊆ U, A.card < d → g A = shift f x A := by
      cases d with
      | zero => exact ⟨_,mass0 _ _ (shift f x),fun _ _ _ => rfl⟩
      | succ i =>
        obtain ⟨g,a,c⟩ := ih (massOne hx p) (by omega) (by omega)
        exact ⟨g,a,fun A m t => c A m (by omega)⟩
    obtain ⟨g,q,ag⟩ := old
    have z := massZero hx p q ag (by omega)
    obtain ⟨f₁,p₁,t₁⟩ := ih q (by omega) (by omega)
    obtain ⟨f₀,p₀,t₀⟩ := ih z (by omega) (by omega)
    refine ⟨combine x f₁ f₀,?_,?_⟩
    · rw [← k'];exact massCombine hx p₁ p₀ (by omega)
    intro A a le
    by_cases mem : x ∈ A
    · have sub : A.erase x ⊆ U := by
        intro y h
        exact (mem_insert.mp (a (mem_erase.mp h).2)).resolve_left (mem_erase.mp h).1
      have t : (A.erase x).card < d := by
        have := card_pos.mpr (show A.Nonempty from ⟨x,mem⟩)
        rw [card_erase_of_mem mem];omega
      rw [combine,ite_eq_left mem,t₁ _ sub (by omega),ag _ sub t,shift,insert_erase mem]
    · have sub : A ⊆ U := fun y m => (mem_insert.mp (a m)).resolve_left (fun e => mem (e ▸ m))
      rw [combine,ite_eq_right mem,t₀ A sub le,t₁ A sub le,Pi.sub_apply,sub_add_cancel]

end Sect212
end
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211 Finset
noncomputable section
namespace Sect212
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {I : Type} [DecidableEq I] {U A B R : Finset I} {x : I} {d k n s t : ℕ} {f g : Finset I → K}

lemma massShift (p : Mass U k (d+1) f) (mem : x ∈ U) (bk : U.card ≤ k) :
    Mass U k d (shift f x) := by
  let W := U.erase x
  have hx : x ∉ W := notMem_erase _ _
  have e : U = insert x W := (insert_erase mem).symm
  rw [e,card_insert_of_notMem hx] at bk
  have e' : k=k-1+1 := by omega
  rw [e,e'] at p
  have v := massOne hx p
  intro A ha i hi
  by_cases h : x ∈ A
  · have z : ∀ T : Finset I, shift f x (A ∪ T) = f (A ∪ T) :=
      fun T => by rw [shift,insert_eq_of_mem (mem_union_left _ h)]
    simp only [z]
    rw [shift,insert_eq_of_mem h,e,e'] 
    exact p _ (by rw [← e];exact ha) i (by omega)
  have a : A ⊆ W := fun y m => mem_erase.mpr ⟨fun u => h (u ▸ m),ha m⟩
  cases i with
  | zero => simp
  | succ i =>
    have eq : shift (shift f x) x = shift f x := by funext T;simp [shift]
    rw [e,splitLevel hx a,eq,v A a _ hi, v A a _ (by omega),
      show k-A.card=k-1-A.card+1 by have := card_le_card a;omega,
      Nat.choose_succ_succ,Nat.cast_add]
    ring

def moment (f : Tab I) : Test I :=
  Finsupp.lsum K (fun s : I →₀ ℕ => (LinearMap.id : K →ₗ[K] K).smulRight (f s.support)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

lemma momMo (f : Tab I) (m : I →₀ ℕ) (c : K) :
    moment f (monomial m c) = c*f m.support := by
  unfold moment
  exact (Finsupp.lsum_single K
    (fun s : I →₀ ℕ => (LinearMap.id : K →ₗ[K] K).smulRight (f s.support)) m c)

end Sect212
end
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211 Finset
noncomputable section
namespace Sect212
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {I : Type} [DecidableEq I] {U A B R : Finset I} {x : I} {d k n s t : ℕ} {f g : Finset I → K}

@[simp] lemma momOne (f : Tab I) : moment f 1 = f ∅ := by
  rw [MvPolynomial.one_def,momMo];simp

lemma momX (f : Tab I) (x : I) (p : P I) :
    moment f (X x*p)=moment (shift f x) p := by
  induction p using MvPolynomial.induction_on' with
  | add a b ih jh => rw [mul_add,map_add,ih,jh,map_add]
  | monomial m a =>
    have e : (X x : P I)=monomial (Finsupp.single x 1) 1 := rfl
    rw [e,monomial_mul_monomial,momMo,momMo,one_mul,Finsupp.support_add_eq_union,
       Finsupp.support_single _ (by decide),singleton_union,shift]

lemma momAgree [Fintype I] (ag : ∀ A ⊆ (univ : Finset I), A.card ≤ d → f A = g A)
    (p : P I) (bd : p.totalDegree ≤ d) : moment f p=moment g p := by
  apply support_sum (fun t => moment f t=moment g t) (by simp)
    (by intro a b c e; rw [map_add,c,e,map_add]) p
  rintro _ h ⟨m,c,rfl⟩
  by_cases z : c=0
  · simp [z]
  rw [momMo,momMo,ag _ (subset_univ _) ?_]
  have v := Multiset.toFinset_card_le (m:=m.toMultiset)
  rw [Finsupp.toFinset_toMultiset] at v
  refine v.trans (le_trans ?_ (h.trans bd))
  rw [totalDegree_monomial _ z]
  exact le_of_eq (Finsupp.card_toMultiset _)

lemma momEl (f : Tab I) (l : List I) (hl : l.Nodup) (s : ℕ) :
    moment f (el (l.map X) s)=level l.toFinset s f := by
  induction l generalizing s f with
  | nil =>
    cases s with
    | zero => simp
    | succ i => simp only [List.map_nil,el,map_zero,List.toFinset_nil,level]
                symm
                apply sum_eq_zero
                intro A a
                have := card_le_card (mem_powersetCard.mp a).1
                have := (mem_powersetCard.mp a).2
                simp_all
  | cons x l ih =>
    have ⟨hx,h⟩ := List.nodup_cons.mp hl
    cases s with
    | zero => simp
    | succ i =>
      rw [List.map_cons,el,map_add,momX,ih _ h,ih _ h,List.toFinset_cons,
          levelIns (show x ∉ l.toFinset by simpa using hx)]

lemma massLift (p : Mass U k s f) (le : s ≤ d) (bd : 2*d ≤ U.card+1) (bk : U.card ≤ k) :
    ∃ g : Tab I, Mass U k d g ∧ ∀ A ⊆ U, A.card ≤ s → g A=f A := by
  induction d with
  | zero => exact ⟨_,mass0 _ _ f,fun _ _ _ => rfl⟩
  | succ i ih =>
    by_cases e : s=i+1
    · exact ⟨_,e ▸ p,fun _ _ _ => rfl⟩
    obtain ⟨h,v,hv⟩ := ih (by omega) (by omega)
    obtain ⟨g,u,gu⟩ := extendMass v (by omega) bk
    exact ⟨g,u,fun A a c => (gu A a (by omega)).trans (hv A a c)⟩

end Sect212
end
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211 Finset
noncomputable section
namespace Sect212
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {I : Type} [DecidableEq I] {U A B R : Finset I} {x : I} {d k n s t : ℕ} {f g : Finset I → K}

def trE (l : List (P I)) (i : ℕ) : P I :=
  ∑ j ∈ range (i+1), ((l.length-j).choose (i-j) : P I)*el l j

lemma trPascal (l : List (P I)) (i : ℕ) :
    (∑ j ∈ range (i+1+1), ((l.length+1-j).choose (i+1-j) : P I)*el l j) =
      trE l (i+1) + trE l i := by
  unfold trE
  rw [sum_range_succ _ (i+1),sum_range_succ _ (i+1)]
  simp only [Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,one_mul]
  rw [add_right_comm _ (el l (i+1)),← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j hj
  have le := mem_range.mp hj
  by_cases gt : l.length < j
  · rw [elOut _ _ gt];simp
  rw [show i+1-j=i-j+1 by omega,show l.length+1-j=l.length-j+1 by omega,
     Nat.choose_succ_succ,Nat.cast_add,add_mul,add_comm]

lemma trRec (l : List (P I)) (z : P I) (i : ℕ) :
    trE (z::l) (i+1) = trE l (i+1)+(z+1)*trE l i := by
  have h := trPascal l i
  unfold trE at *
  rw [List.length_cons,sum_range_succ'] 
  rw [sum_range_succ'] at h
  simp only [Nat.add_sub_add_right,el,el0, mul_add,sum_add_distrib] at h ⊢
  rw [add_mul (z:P I) 1, one_mul,mul_sum]
  have w : (∑ j ∈ range (i+1), ((l.length-j).choose (i-j) : P I)*(z*el l j)) =
      (∑ j ∈ range (i+1), z*(((l.length-j).choose (i-j) : P I)*el l j)) :=
    sum_congr rfl (fun _ _ => mul_left_comm ..)
  rw [w]
  linear_combination h

lemma affineEl (l : List (P I)) (i : ℕ) :
    el (l.map (·+1)) i=trE l i := by
  induction l generalizing i with
  | nil =>
    cases i with
    | zero => simp [trE]
    | succ i =>
      unfold trE
      rw [sum_range_succ'];simp [el]
  | cons z l ih =>
    cases i with
    | zero => simp [trE]
    | succ i => rw [List.map_cons,el,ih,ih,trRec]

end Sect212
end
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211 Finset
noncomputable section
namespace Sect212
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {I : Type} [DecidableEq I] {U A B R : Finset I} {x : I} {d k n s t : ℕ} {f g : Finset I → K}

lemma repOneEl {C : Type} [CommRing C] (n i : ℕ) :
    el (List.replicate n (1:C)) i = ((n.choose i):C) := by
  induction n generalizing i with
  | zero => cases i <;> simp [el]
  | succ n ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.replicate_succ,el,ih,ih,Nat.choose_succ_succ,Nat.cast_add];ring

lemma offThree (n i : ℕ) (h : i%3 ≠ 0) :
    el (List.replicate (3*n) (1:K)) i = 0 := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => omega
    | succ i => simp [el]
  | succ n ih =>
    rw [Nat.mul_succ,List.replicate_succ,List.replicate_succ,List.replicate_succ]
    have z : (3:K)=0 := by decide
    match i with
    | 0 => omega
    | 1 =>
      simp only [el,el0]
      linear_combination ih 1 (by decide) + z
    | 2 =>
      simp only [el,el0]
      linear_combination ih 2 (by decide) + (el (List.replicate (3*n) (1:K)) 1 + 1) * z
    | i+3 =>
      rw [triple,ih _ h,ih i (by omega),mul_zero,add_zero]

lemma choosePow (n i : ℕ) (h : i < 3^n) (hi : 0 < i) :
    ((3^n).choose i : K) = 0 := by
  induction n generalizing i with
  | zero => rw [pow_zero] at h;omega
  | succ n ih =>
    rw [← repOneEl,pow_succ']
    by_cases m : i%3=0
    · rw [pow_succ] at h
      rw [show i=3*(i/3) by omega,repeat3,one_pow,repOneEl]
      exact ih _ (by omega) (by omega)
    exact offThree _ _ m

lemma chooseShift (n a i : ℕ) (h : i < 3^n) :
    ((a+3^n).choose i : K) = (a.choose i : K) := by
  induction a generalizing i with
  | zero =>
    cases i with
    | zero => simp
    | succ i => simp [choosePow _ _ h (Nat.succ_pos i)]
  | succ a ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.succ_add,Nat.choose_succ_succ,Nat.choose_succ_succ,Nat.cast_add,
        Nat.cast_add,ih _ h,ih _ (by omega)]

end Sect212
end
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211 Finset
noncomputable section
namespace Sect212
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {I : Type} [DecidableEq I] {U A B R : Finset I} {x : I} {d k n s t : ℕ} {f g : Finset I → K}

lemma elPad (l : List (P I)) (k i : ℕ) :
    el (List.replicate k 0 ++ l) i=el l i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append]
    cases i with
    | zero => simp
    | succ i => rw [el,ih,zero_mul,add_zero]

lemma elBalance (k i : ℕ) (h : i%2=1) :
    el ((List.replicate k (0:P I) ++ List.replicate k 1).map (·+1)) i = 0 := by
  have two : (1:P I)+1 = -1 := by
    apply eq_neg_of_add_eq_zero_left
    convert (three (V:=I)) using 1;ring
  let a := List.replicate k (1:P I)
  let b := List.replicate k (-1:P I)
  rw [List.map_append,List.map_replicate,List.map_replicate,zero_add,two]
  have e : (a++b).map Neg.neg=b++a := by simp [a,b]
  have neg : (-1:P I)^i= -1 := by
    rw [show i=2*(i/2)+1 by omega,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul]
  have z := elNeg (a++b) i
  rw [e,elPerm List.perm_append_comm,neg,neg_one_mul] at z
  change el (a++b) i=0
  linear_combination -z + el (a++b) i * three

lemma mapMulNat (L : Test I) (p : P I) (n : ℕ) :
    L (↑n*p)=(n:K)*L p := by rw [← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]

lemma momentOdd (l : List I) (hl : l.Nodup) (m : Mass l.toFinset k d f)
    (bal : l.length+3^n=k+k) (bound : d < 3^n) (len : d ≤ l.length)
    (i : ℕ) (hi : i ≤ d) (odd : i%2=1) :
    moment f (el ((l.map X).map (·+1)) i)=0 := by
  have h := elBalance (I:=I) k i odd
  rw [affineEl] at h
  rw [affineEl,← (show moment f 0=0 by simp),← h]
  unfold trE
  rw [map_sum,map_sum]
  apply sum_congr rfl
  intro j hj
  have bj := mem_range.mp hj
  have u := m ∅ (empty_subset _) j (by simp;omega)
  simp only [sdiff_empty,empty_union,card_empty,Nat.sub_zero] at u
  rw [List.length_map,List.length_append,List.length_replicate,List.length_replicate,
    mapMulNat,mapMulNat,momEl _ l hl,u,elPad,repOneEl,
    show k+k-j=l.length-j+3^n by omega,chooseShift _ _ _ (by omega)]
  have v := mapMulNat (moment f) 1 (k.choose j)
  rw [mul_one,momOne] at v
  rw [v]

end Sect212
end
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211 Finset
noncomputable section
namespace Sect212
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {I : Type} [DecidableEq I] {U A B R : Finset I} {x : I} {d k n s t : ℕ} {f g : Finset I → K}

def aug (l : List I) (d : ℕ) : Set (P I) :=
  {p | (∃ x, p=H (X x)) ∨ (∃ i, i ≤ d ∧ i%2=1 ∧ p=el (l.map X) i)}

def trX (x : I) : P I := X x+1

lemma trEl (l : List I) (i : ℕ) :
    aeval trX (el (l.map X : List (P I)) i) = el ((l.map X).map (·+1)) i := by
  induction l generalizing i with
  | nil => cases i <;> simp [el]
  | cons x l ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.map_cons,el,map_add,map_mul,aeval_X,ih,trX]

lemma trSquare (f : Tab I) (x : I) : moment f (aeval trX (H (X x)))=0 := by
  rw [H,map_sub,map_one,map_pow,aeval_X,trX]
  have u : (X x+1 : P I)^2-1 = X x*(X x*1)-X x*1 := by
    linear_combination (X x:P I)*three
  rw [u,map_sub,momX,momX,momX,momOne,momOne,shift,shift,shift,insert_idem,sub_self]

/-- Sound against arbitrary dynamic PC lines including cancellations and remultiplications. -/
theorem augmentedSound [Fintype I] (l : List I) (hl : l.Nodup) (full : l.toFinset=univ)
    (bal : l.length+3^n=k+k) (bound : d+1 < 3^n) (bk : l.length ≤ k)
    (sz : 2*(d+1) ≤ l.length+1) {p : P I} (hp : Dv (aug l (d+1)) (d+1) p)
    (m : Mass univ k (d+1) f) :
    moment f (aeval trX p)=0 := by
  have u : (univ : Finset I).card=l.length := full ▸ List.toFinset_card_of_nodup hl
  induction hp generalizing f with
  | ax a _ =>
    rcases a with ⟨x,rfl⟩|⟨i,le,odd,rfl⟩
    · exact trSquare _ _
    rw [trEl]
    apply momentOdd l hl _ bal bound (by omega) i le odd
    rw [full];exact m
  | zero => simp
  | add _ _ ia ib => rw [map_add,map_add,ia m,ib m,zero_add]
  | smul c _ ih => rw [map_smul,map_smul,ih m,smul_zero]
  | @mulX i p _ deg ih =>
    by_cases z : p=0
    · simp [z]
    have hi := deg_of_mulX i z
    obtain ⟨g,mg,ag⟩ := extendMass (massShift m (mem_univ i) (by omega))
      (by omega) (by omega)
    have h := affineDeg trX (fun x => (totalDegree_add ..).trans (by simp)) p
    rw [map_mul,aeval_X,trX,add_mul,one_mul,map_add,momX,← momAgree ag _ (by omega),
      ih mg,ih m,zero_add]

end Sect212
end
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211 Finset
noncomputable section
namespace Sect212
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {I : Type} [DecidableEq I] {U A B R : Finset I} {x : I} {d k n s t : ℕ} {f g : Finset I → K}

lemma massNull (U : Finset I) (k d : ℕ) : Mass U k d 0 := by
  intro A h i hi
  simp [level]

lemma unmapX (l : List (P I)) (h : ∀ a ∈ l, ∃ x : I, X x=a) :
    ∃ t : List I, t.map X=l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons z l ih =>
    obtain ⟨x,rfl⟩ := h z (by simp)
    obtain ⟨t,rfl⟩ := ih (fun a m => h a (List.mem_cons_of_mem _ m))
    exact ⟨x::t,rfl⟩

lemma momDiff (f : Tab I) (x y : I) (p : P I) :
    moment f (aeval trX ((X x-X y)*p))=
    moment (shift f x - shift f y) (aeval trX p) := by
  rw [map_mul,map_sub,aeval_X,aeval_X,trX,trX,add_sub_add_right_eq_sub,sub_mul,
    map_sub,momX,momX]
  generalize aeval trX p = q
  induction q using MvPolynomial.induction_on' with
  | add _ _ u v => rw [map_add,map_add,map_add,← u,← v];ring
  | monomial a c => rw [momMo,momMo,momMo,Pi.sub_apply,mul_sub]

/-- A single normalized table can detect a prescribed product with value 1. -/
theorem seed {j : ℕ} {S : List (P I)} {p : P I} (pa : Pair S j p)
    (l : List I) (hl : l.Nodup) (seq : l.map X=S)
    (room : 2*j+1 ≤ l.length) (bk : l.length ≤ k) :
    ∃ f : Tab I, Mass l.toFinset k j f ∧ f ∅=1 ∧
      ∀ h : Tab I, (∀ A ⊆ l.toFinset, A.card ≤ j → h A=f A) →
        moment h (aeval trX p)=1 := by
  induction pa generalizing l k with
  | nil S =>
    refine ⟨fun _ => 1,mass0 _ _ _,rfl,?_⟩
    intro h e
    rw [map_one,momOne]
    exact e ∅ (empty_subset _) (by simp)
  | @step S T a b v j perm part ih =>
    subst S
    obtain ⟨l',e⟩ := unmapX _ (fun z m =>
      let ⟨i,_,q⟩ := List.mem_map.mp (perm.symm.subset m)
      ⟨i,q⟩)
    have z := (List.map_perm_map_iff X_injective).mp (perm.trans (List.Perm.of_eq e.symm))
    obtain ⟨x,t,rfl,rfl,eq⟩ := List.map_eq_cons_iff.mp e
    obtain ⟨y,u,rfl,rfl,eq'⟩ := List.map_eq_cons_iff.mp eq
    have rev : l.toFinset=(x::y::u).toFinset := by
      ext i;simp only [List.mem_toFinset,z.mem_iff]
    have du := z.nodup hl
    have len := z.length_eq
    simp only [List.length_cons] at len
    simp only [List.nodup_cons] at du
    let U := u.toFinset
    have hu : U.card=u.length := List.toFinset_card_of_nodup du.2.2
    have hx : x ∉ insert y U := by simpa [U] using du.1
    have hy : y ∉ U := by simpa [U] using du.2.1
    obtain ⟨f,m,o,r⟩ := ih u du.2.2 eq' (k:=k-1) (by omega) (by omega)
    change Mass U _ _ f at m
    obtain ⟨g,mg,ag⟩ := extendMass m (by omega) (by omega)
    have q := massCombine hy (massNull U (k-2) (j+1))
      (show Mass U (k-2+1) (j+1) g by rw [show k-2+1=k-1 by omega];exact mg) (by omega)
    rw [show k-2+1=k-1 by omega] at q
    have q' := massCombine hx q (massNull _ _ _) (by omega)
    rw [show k-1+1=k by omega] at q'
    rw [rev,List.toFinset_cons,List.toFinset_cons]
    refine ⟨_,q',?_,?_⟩
    · simp [combine,ag ∅ (empty_subset _) (by simp),o]
    intro h e
    rw [momDiff]
    apply r
    intro A sa c
    have aa : A ⊆ insert y U := Subset.trans sa (subset_insert _ _)
    have ay := miss hy sa
    have ax := miss hx aa
    have ax' : x ∉ insert y A := miss hx (insert_subset_insert y sa)
    rw [Pi.sub_apply,shift,shift,e (insert x A) (insert_subset_insert x aa)
      (by rw [card_insert_of_notMem ax];omega),
      e (insert y A) (Subset.trans (insert_subset_insert y sa) (subset_insert _ _))
        (by rw [card_insert_of_notMem ay];omega)]
    simp [combine,ax,ax',ay,ag A sa c]

end Sect212
end
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211 Finset
noncomputable section
namespace Sect212
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {I : Type} [DecidableEq I] {U A B R : Finset I} {x : I} {d k n s t : ℕ} {f g : Finset I → K}

def signed (f : Tab I) : Test I := (moment f).comp (aeval trX).toLinearMap

lemma balance (m : ℕ) (h : m%2=1) :
    ∃ k n : ℕ, m+3^n=k+k ∧ m < 3^n ∧ m ≤ k := by
  have gt : m < 3^m := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)
  have odd (i : ℕ) : 3^i%2=1 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ];omega
  have z := odd m
  exact ⟨(m+3^m)/2,m,by omega,gt,by omega⟩

/-- Full augmented single-ring lower bound. The separator is normalized and
    takes value 1 on an arbitrary prescribed matching, including the empty one. -/
theorem augmentedDual [Fintype I] (l : List I) (hl : l.Nodup) (full : l.toFinset=univ)
    {r j : ℕ} {p : P I} (len : l.length=2*r+1) (dj : j ≤ d+1)
    (bd : d ≤ r) (pa : Pair (l.map X) j p) :
    ∃ L : Test I, Kills (aug l (d+1)) (d+1) L ∧ L 1=1 ∧ L p=1 := by
  obtain ⟨k,n,b,strong,bk⟩ := balance l.length (by omega)
  have t := pairSize pa
  rw [List.length_map] at t
  obtain ⟨f,m,o,hit⟩ := seed pa l hl rfl (by omega) bk
  have u := List.toFinset_card_of_nodup hl
  obtain ⟨g,mg,ag⟩ := massLift m dj (by omega) (by omega)
  rw [full] at mg
  refine ⟨signed g,fun p hp => augmentedSound l hl full b (by omega) bk (by omega) hp mg,?_,
    hit g ag⟩
  change moment g (aeval trX 1)=1
  rw [map_one,momOne,ag ∅ (empty_subset _) (by simp),o]

theorem augmentedLower [Fintype I] (l : List I) (hl : l.Nodup) (full : l.toFinset=univ)
    {r j : ℕ} {p : P I} (len : l.length=2*r+1) (dj : j ≤ d+1)
    (bd : d ≤ r) (pa : Pair (l.map X) j p) :
    ¬ PC3Refutable (aug l (d+1)) (d+1) ∧ ¬ Dv (aug l (d+1)) (d+1) p := by
  obtain ⟨_,u,v,w⟩ := augmentedDual l hl full len dj bd pa
  exact ⟨fun hp => one_ne_zero (v.symm.trans (u _ hp)),
         fun hp => one_ne_zero (w.symm.trans (u _ hp))⟩

theorem fullPairUpper (l : List I) {r : ℕ} {p : P I}
    (len : l.length=2*r+1) (pa : Pair (l.map X) r p) :
    Dv (aug l (r+1)) (r+2) p := by
  have sg : Signs (aug l (r+1)) (r+2) (l.map X) := by
    intro a ha
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    have h : Low (X x : P I) := by simp [Low]
    exact ⟨h,.ax (.inl ⟨x,rfl⟩) ((hh h).trans (by omega))⟩
  have sum : Dv (aug l (r+1)) (r+2) (1*el (l.map X) 1) := by
    rw [one_mul]
    exact .ax (.inr ⟨1,by omega,by decide,rfl⟩) ((elDeg sg _).trans (by omega))
  have eq := drain sg pa (by rw [List.length_map,len]) sum (by simp)
  rwa [one_mul] at eq

theorem augmentedJump [Fintype I] (l : List I) (hl : l.Nodup) (full : l.toFinset=univ)
    {r : ℕ} {p : P I} (len : l.length=2*r+1) (pa : Pair (l.map X) r p) :
    ∃ L : Test I, Kills (aug l (r+1)) (r+1) L ∧ L 1=1 ∧ L p=1 ∧
      Dv (aug l (r+1)) (r+2) p ∧
      ¬ ∃ T : Test I, Kills (aug l (r+1)) (r+2) T ∧
        ∀ q : P I, q.totalDegree ≤ r → T q=L q := by
  obtain ⟨L,u,v,w⟩ := augmentedDual l hl full len (by omega : r ≤ r+1) le_rfl pa
  have up := fullPairUpper l len pa
  refine ⟨L,u,v,w,up,?_⟩
  rintro ⟨T,kill,agree⟩
  have deg : p.totalDegree ≤ r := by
    obtain ⟨_,exp⟩ := exprPair (List.Subset.refl _) pa (fun _ => 0)
    apply exp.deg (A:=(Set.univ : Set (P I))) (d:=2)
    intro a h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    have h : Low (X i : P I) := by simp [Low]
    exact ⟨h,.ax (Set.mem_univ _) (hh h)⟩
  exact one_ne_zero (w.symm.trans ((agree p deg).symm.trans (kill _ up)))

end Sect212
end
#check Sect212.oddCoeff
#print axioms Sect212.oddCoeff
#check Sect212.dropExceptPower
#print axioms Sect212.dropExceptPower
#check Sect212.powerCriterion
#print axioms Sect212.powerCriterion
#check Sect212.gapExists
#print axioms Sect212.gapExists
#check Sect212.allTargets
#print axioms Sect212.allTargets
#check Sect212.boundaryZero
#print axioms Sect212.boundaryZero
#check Sect212.boundaryRepr
#print axioms Sect212.boundaryRepr
#check Sect212.extendMass
#print axioms Sect212.extendMass
#check Sect212.massLift
#print axioms Sect212.massLift
#check Sect212.massShift
#print axioms Sect212.massShift
#check Sect212.momentOdd
#print axioms Sect212.momentOdd
#check Sect212.augmentedSound
#print axioms Sect212.augmentedSound
#check Sect212.seed
#print axioms Sect212.seed
#check Sect212.augmentedDual
#print axioms Sect212.augmentedDual
#check Sect212.augmentedLower
#print axioms Sect212.augmentedLower
#check Sect212.fullPairUpper
#print axioms Sect212.fullPairUpper
#check Sect212.augmentedJump
#print axioms Sect212.augmentedJump
