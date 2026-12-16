import Walk210
import Moments209

/-! Section 211. A strict upper bound r+2 for all odd bases and all heights.
    Target definitions are imported unchanged from the pinned upstream file. -/

/-! 1. Moment compression by disjoint differences -/
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210
noncomputable section
namespace Sect211
set_option maxHeartbeats 1700000
variable {V : Type} {A : Set (P V)} {d b t h : ℕ} {w x y q p : P V}
  {S R Y : List (P V)} {L : Test V}

def Signs (A : Set (P V)) (d : ℕ) (S : List (P V)) : Prop :=
  ∀ z ∈ S, Low z ∧ Dv A d (H z)

inductive Pair : List (P V) → ℕ → P V → Prop where
  | nil (B : List (P V)) : Pair B 0 1
  | step {B B' : List (P V)} {a z u : P V} {i : ℕ}
      (seq : B.Perm (a::z::B')) (part : Pair B' i u) : Pair B (i+1) ((a-z)*u)

def Block (A : Set (P V)) (d : ℕ) (w : P V) (S : List (P V)) (t : ℕ) : Prop :=
  ∀ p, Pair S t p → Dv A d (w*p)

lemma Signs.restrict (s : Signs A d S) (u : Y ⊆ S) : Signs A d Y :=
  fun z m => s z (u m)

lemma wordDeg (s : Signs A d S) (u : Y ⊆ S) : Y.prod.totalDegree ≤ Y.length := by
  induction Y with
  | nil => simp
  | cons x Y ih =>
    have hx := (s x (u (by simp))).1
    have hy := ih (List.Subset.trans (List.subset_cons_of_subset _ (List.Subset.refl _)) u)
    rw [List.prod_cons,List.length_cons]
    exact (totalDegree_mul ..).trans (by unfold Low at hx; omega)

lemma bmul {a c : ℕ} (f : x.totalDegree ≤ a) (g : y.totalDegree ≤ c) :
    (x*y).totalDegree ≤ a+c := (totalDegree_mul ..).trans (Nat.add_le_add f g)

lemma square (s : Signs A d S) (m : x ∈ S) (k : Kills A d L)
    (a : w.totalDegree+q.totalDegree+Y.length+2 ≤ d) (u : Y ⊆ S) :
    L (w*q*(x*x*Y.prod)) = L (w*q*Y.prod) := by
  obtain ⟨hx,hhx⟩ := s x m
  have e := k _ (times hhx (w*q*Y.prod)
    ((Nat.add_le_add (bmul (totalDegree_mul ..) (wordDeg s u)) (hh hx)).trans a))
  rw [← sub_eq_zero, ← map_sub]
  convert e using 2
  unfold H; ring

/-- A word with no repeated letters embeds positionally. -/
lemma slots (u : Y ⊆ S) :
    (∃ R, S.Perm (Y++R)) ∨ ∃ x Z, Y.Perm (x::x::Z) := by
  classical
  induction Y generalizing S with
  | nil => exact .inl ⟨S,by simp⟩
  | cons x Y ih =>
    by_cases hy : x ∈ Y
    · exact .inr ⟨x,_,(List.perm_cons_erase hy).cons x⟩
    have e := List.perm_cons_erase (a:=x) (l:=S) (u (by simp))
    have sub : Y ⊆ S.erase x := by
      intro z hz
      have t := e.mem_iff.mp (u (List.mem_cons_of_mem x hz))
      exact (List.mem_cons.mp t).resolve_left (by rintro rfl; exact hy hz)
    rcases ih sub with ⟨R,g⟩|⟨z,Z,g⟩
    · exact .inl ⟨R,e.trans (g.cons x)⟩
    · exact .inr ⟨z,x::Z,(g.cons x).trans ((List.Perm.swap ..).trans
        ((List.Perm.swap ..).cons z))⟩

lemma shorten (s : Signs A d S) (k : Kills A d L)
    (blk : Block A d w (Y++R) t) (u : Y++R ⊆ S) (size : 2*t ≤ Y.length)
    (a : w.totalDegree+q.totalDegree+Y.length ≤ d)
    (small : ∀ Z : List (P V), Z ⊆ S → Z.length < Y.length → L (w*q*Z.prod) = 0) :
    L (w*q*Y.prod) = 0 := by
  induction t generalizing w q Y with
  | zero =>
    have e := blk _ (.nil _)
    rw [mul_one] at e
    have sub : Y ⊆ S := fun _ hz => u (List.mem_append_left _ hz)
    have j := k _ (times e (q*Y.prod)
      ((Nat.add_le_add (bmul (le_refl q.totalDegree) (wordDeg s sub)) (le_refl w.totalDegree)).trans (by omega)))
    convert j using 2; ring
  | succ t ih =>
    match Y with
    | [] => simp at size
    | [_] => simp only [List.length_cons,List.length_nil] at size; omega
    | x::y::Z =>
      have mx : x ∈ S := u (by simp)
      have my : y ∈ S := u (by simp)
      have sub : Z++R ⊆ S := fun _ hz => u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
      have hz : Z ⊆ S := fun _ hm => sub (List.mem_append_left _ hm)
      have next : Block A d (w*(x-y)) (Z++R) t := by
        intro p hp; rw [mul_assoc]
        exact blk _ (.step (List.Perm.refl _) hp)
      simp only [List.length_cons] at size a small
      have db := bmul (le_refl w.totalDegree) (lowSub (s _ mx).1 (s _ my).1)
      have dq := bmul (le_refl q.totalDegree) (s _ my).1
      have aux (B : List (P V)) (v : B ⊆ S) (lt : B.length < Z.length) :
          L (w*(x-y)*(q*y)*B.prod) = 0 := by
        have ex := small (x::y::B) (List.cons_subset.mpr ⟨mx,List.cons_subset.mpr ⟨my,v⟩⟩)
          (by simp; omega)
        have ey := small (y::y::B) (List.cons_subset.mpr ⟨my,List.cons_subset.mpr ⟨my,v⟩⟩)
          (by simp; omega)
        rw [show w*(x-y)*(q*y)*B.prod = w*q*(x::y::B).prod - w*q*(y::y::B).prod by
          simp only [List.prod_cons]; ring, map_sub,ex,ey,sub_zero]
      have cut := ih next sub (by omega) (q:=q*y) (by omega) aux
      have sq := square (w:=w) (q:=q) s my k (by omega) hz
      rw [show w*q*(x::y::Z).prod = w*(x-y)*(q*y)*Z.prod + w*q*(y*y*Z.prod) by
        simp only [List.prod_cons]; ring, map_add,cut,sq,small _ hz (by omega),add_zero]

end Sect211
end

/-! 2. Conditioning preserving a prescribed nonzero test -/
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210
noncomputable section
namespace Sect211
set_option maxHeartbeats 1700000
variable {V : Type} {A : Set (P V)} {d b t h : ℕ} {w x y q p : P V}
  {S R Y : List (P V)} {L : Test V}

def Fixed (L : Test V) (w : P V) (S : List (P V)) (b : ℕ) (x : P V) (c : K) : Prop :=
  ∀ Y : List (P V), Y ⊆ S → Y.length < b → L (w*(x-C c)*Y.prod) = 0

lemma restore (s : Signs A d S) (k : Kills A d L) (blk : Block A d w S t)
    (size : 2*t < b) (a : w.totalDegree + b ≤ d) (m : x ∈ S) {c : K}
    (small : Fixed L w S (b-1) x c) : Fixed L w S b x c := by
  intro Y u lt
  by_cases short : Y.length < b-1
  · exact small _ u short
  have low : (x-C c).totalDegree ≤ 1 := lowSub (s _ m).1 (by simp [Low])
  rcases slots u with ⟨R,e⟩|⟨z,Z,e⟩
  · have bl : Block A d w (Y++R) t := by
      intro p hp
      apply blk
      cases hp with
      | nil => exact .nil _
      | step seq part => exact .step (e.trans seq) part
    exact shorten s k bl e.symm.subset (by omega) (by omega)
      (fun B m' t' => small B m' (by omega))
  · have eq := e.length_eq
    simp only [List.length_cons] at eq
    have sub := List.Subset.trans e.symm.subset u
    simp only [List.cons_subset] at sub
    rw [e.prod_eq, List.prod_cons, List.prod_cons, ← mul_assoc z,
        square (w:=w) (q:=x-C c) s sub.1 k (by omega) sub.2.2]
    exact small _ sub.2.2 (by omega)

lemma tilt (k : Kills A d L) (l : Low x) (hd : 1 ≤ d) (ne : L q ≠ 0) :
    ∃ (T : Test V) (c : K), Kills A d T ∧ T q ≠ 0 ∧ c^2 = 1 ∧
      ∀ p : P V, p.totalDegree < d → T p = L p + c * L (x*p) := by
  let F : Test V := L.comp (LinearMap.mulLeft K x)
  obtain ⟨M,e,g⟩ := (extension_iff A d (d-1) F).mpr (by
    intro p hp h
    exact k _ (times hp x (by unfold Low at l; omega)))
  have pick : ∃ c : K, c^2=1 ∧ L q + c*M q ≠ 0 := by
    by_cases z : L q + M q = 0
    · refine ⟨-1,by simp,?_⟩
      intro bad
      apply ne
      have f : (2:K) * L q = 0 := by linear_combination z + bad
      exact (mul_eq_zero.mp f).resolve_left (by decide)
    · exact ⟨1,by simp,by simpa using z⟩
  obtain ⟨c,hc,hq⟩ := pick
  refine ⟨L + c • M,c,?_,hq,hc,?_⟩
  · intro p hp
    change L p + c * M p = 0
    rw [k _ hp,e _ hp,mul_zero,add_zero]
  · intro p hp
    change L p + c*M p = _
    rw [g p (by omega)]; rfl

lemma lockAll (s : Signs A d S) (blk : Block A d w S t) (size : 2*t < b)
    (a : w.totalDegree + b ≤ d) (nq : ¬ Dv A d q) (R : List (P V)) (u : R ⊆ S) :
    ∃ L : Test V, Kills A d L ∧ L q ≠ 0 ∧
      ∀ x ∈ R, ∃ c : K, c^2=1 ∧ Fixed L w S b x c := by
  induction R with
  | nil =>
    obtain ⟨L,ne,van⟩ := Submodule.exists_le_ker_of_notMem (K:=K) (V:=P V)
      (p:=space A d) (v:=q) (show q ∉ space A d from nq)
    exact ⟨L,fun _ hp => van hp,ne,by simp⟩
  | cons y R ih =>
    obtain ⟨my,u⟩ := List.cons_subset.mp u
    obtain ⟨L,k,ne,g⟩ := ih u
    obtain ⟨T,c,k',ne',hc,f⟩ := tilt k (s y my).1 (by omega) ne
    refine ⟨T,k',ne',?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|mx
    · refine ⟨c,hc,restore s k' blk size a my ?_⟩
      intro Y v lt
      have ly := (s x my).1
      have l := bmul (bmul (le_refl w.totalDegree) (lowSub ly (show Low (C c : P V) by simp [Low]))) (wordDeg s v)
      have z := k _ (times (s _ my).2 (w*Y.prod)
        ((Nat.add_le_add (bmul le_rfl (wordDeg s v)) (hh ly)).trans (by omega)))
      have cc : (C c : P V)^2 = 1 := by rw [← map_pow,hc,map_one]
      rw [f _ (by omega), ← smul_eq_mul c, ← map_smul, ← C_mul', ← map_add]
      rw [show w*(x-C c)*Y.prod+C c*(x*(w*(x-C c)*Y.prod)) =
         C c * (w*Y.prod*H x) by unfold H; linear_combination (-w*x*Y.prod)*cc,
         C_mul',map_smul,z,smul_zero]
    · obtain ⟨e,he,lock⟩ := g x mx
      refine ⟨e,he,restore s k' blk size a (u mx) ?_⟩
      intro Y v lt
      have l := bmul (bmul (le_refl w.totalDegree)
        (lowSub (s _ (u mx)).1 (show Low (C e : P V) by simp [Low]))) (wordDeg s v)
      rw [f _ (by omega),lock Y v (by omega),
        show y*(w*(x-C e)*Y.prod) = w*(x-C e)*(y::Y).prod by rw [List.prod_cons]; ring,
        lock _ (List.cons_subset.mpr ⟨my,v⟩) (by simp; omega),mul_zero,add_zero]

def Pure (L : Test V) (w : P V) (S : List (P V)) (b : ℕ) (e : P V → K) : Prop :=
  (∀ z ∈ S, e z ^ 2 = 1) ∧
  ∀ Y : List (P V), Y ⊆ S → Y.length ≤ b → L (w*Y.prod) = L w * (Y.map e).prod

/-- A prescribed test stays nonzero while all words of length at most b
    factor after multiplication by w. -/
theorem condition (s : Signs A d S) (blk : Block A d w S t) (size : 2*t < b)
    (a : w.totalDegree + b ≤ d) (nq : ¬ Dv A d q) :
    ∃ (L : Test V) (e : P V → K), Kills A d L ∧ L q ≠ 0 ∧ Pure L w S b e := by
  classical
  obtain ⟨L,k,ne,fix⟩ := lockAll s blk size a nq S (List.Subset.refl _)
  let e := fun x => if m : x ∈ S then (fix x m).choose else 1
  have prop (x) (m : x ∈ S) : e x ^ 2 = 1 ∧ Fixed L w S b x (e x) := by
    dsimp [e]; rw [dite_eq_left m]; exact (fix x m).choose_spec
  refine ⟨L,e,k,ne,fun x m => (prop x m).1,?_⟩
  intro Y u aY
  induction Y with
  | nil => simp
  | cons x Y ih =>
    obtain ⟨m,v⟩ := List.cons_subset.mp u
    simp only [List.length_cons] at aY
    have f := (prop x m).2 Y v (by omega)
    rw [show w*(x-C (e x))*Y.prod = w*(x::Y).prod - C (e x)*(w*Y.prod) by
      rw [List.prod_cons]; ring, map_sub,C_mul',map_smul,smul_eq_mul,sub_eq_zero] at f
    rw [f,ih v (by omega),List.map_cons,List.prod_cons];ring

end Sect211
end

/-! 3. Transport of odd elementary coefficients after deleting pairs -/
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210
noncomputable section
namespace Sect211
set_option maxHeartbeats 1700000
variable {V : Type} {A : Set (P V)} {d b t h : ℕ} {w x y q p : P V}
  {S R Y : List (P V)} {L : Test V}

section Elementary
variable {B : Type} [CommRing B]

def el : List B → ℕ → B
  | [], 0 => 1
  | [], _+1 => 0
  | _::_, 0 => 1
  | x::xs, i+1 => el xs (i+1) + x * el xs i

@[simp] lemma el0 (U : List B) : el U 0 = 1 := by cases U <;> rfl

lemma el2 (a c : B) (U : List B) (n : ℕ) :
    el (a::c::U) (n+2) = el U (n+2) + (a+c)*el U (n+1) + (a*c)*el U n := by
  simp only [el];ring

lemma el1 (a c : B) (U : List B) :
    el (a::c::U) 1 = el U 1 + (a+c) := by
  simp only [el,el0];ring

lemma elPerm {U T : List B} (p : U.Perm T) (i : ℕ) : el U i = el T i := by
  induction p generalizing i with
  | nil => rfl
  | cons a _ ih => cases i <;> simp only [el,ih]
  | swap a c U =>
    match i with
    | 0 => rfl
    | 1 => rw [el1,el1,add_comm a c]
    | n+2 => rw [el2,el2,add_comm a c,mul_comm a c]
  | trans _ _ ih jh => exact (ih _).trans (jh _)

lemma elOut (U : List B) (i : ℕ) (h : U.length < i) : el U i = 0 := by
  induction U generalizing i with
  | nil => cases i with
    | zero => simp at h
    | succ => rfl
  | cons a U ih =>
    simp only [List.length_cons] at h
    cases i with
    | zero => omega
    | succ i => rw [el,ih _ (by omega),ih i (by omega),mul_zero,add_zero]

lemma elTop (U : List B) : el U U.length = U.prod := by
  induction U with
  | nil => rfl
  | cons a U ih =>
    rw [List.length_cons,el,elOut _ _ (by omega),ih,zero_add,List.prod_cons]

lemma elNeg (U : List B) (i : ℕ) :
    el (U.map Neg.neg) i = (-1)^i * el U i := by
  induction U generalizing i with
  | nil => cases i <;> simp [el]
  | cons a U ih =>
    cases i with
    | zero => simp
    | succ n => rw [List.map_cons,el,ih,ih,el,pow_succ];ring

end Elementary

lemma elDeg (s : Signs A d S) (i : ℕ) : (el S i).totalDegree ≤ i := by
  induction S generalizing i with
  | nil => cases i <;> simp [el]
  | cons x S ih =>
    have ss := s.restrict (show S ⊆ x::S from fun _ m => List.mem_cons_of_mem _ m)
    cases i with
    | zero => simp
    | succ n =>
      rw [el]
      exact (totalDegree_add ..).trans (max_le (ih ss _)
        ((bmul (s x (by simp)).1 (ih ss n)).trans (by omega)))

def OddRows (A : Set (P V)) (d : ℕ) (w : P V) (S : List (P V)) (b : ℕ) : Prop :=
  ∀ i : ℕ, i%2=1 → i ≤ b → Dv A d (w*el S i)

lemma peel (s : Signs A d S) (od : OddRows A d w S (b+1))
    (e : S.Perm (x::y::R)) (bd : w.totalDegree + (b+1) ≤ d) :
    OddRows A d (w*(x-y)) R b := by
  have m := s.restrict e.symm.subset
  obtain ⟨lx,hx⟩ := m x (by simp)
  obtain ⟨ly,hy⟩ := m y (by simp)
  have r := m.restrict (show R ⊆ x::y::R from fun _ t' =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ t'))
  have mid : Dv A d ((x-y)*(x+y)) := by
    convert minus hx hy using 1; unfold H; ring
  have dm := bmul (lowSub lx ly) (lowAdd lx ly)
  intro i oi le
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have key := times (od i oi (by omega)) (x-y)
      ((Nat.add_le_add (lowSub lx ly) (bmul le_rfl (elDeg s i))).trans (by omega))
    rw [elPerm e] at key
    match i with
    | 0 => omega
    | 1 =>
      rw [el1] at key
      convert minus key (times mid w ((Nat.add_le_add le_rfl dm).trans (by omega))) using 1
      ring
    | n+2 =>
      rw [el2] at key
      have j := times mid (w*el R (n+1))
        ((Nat.add_le_add (bmul le_rfl (elDeg r _)) dm).trans (by omega))
      have g := times hx (w*y*el R n)
        ((Nat.add_le_add (bmul (bmul le_rfl ly) (elDeg r _)) (hh lx)).trans (by omega))
      have z := times hy (w*x*el R n)
        ((Nat.add_le_add (bmul (bmul le_rfl lx) (elDeg r _)) (hh ly)).trans (by omega))
      convert (minus (minus key j) (minus g z)).add (ih n (by omega) (by omega) (by omega)) using 1
      unfold H; ring

end Sect211
end

/-! 4. Evaluation with a formal degree budget -/
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210
noncomputable section
namespace Sect211
set_option maxHeartbeats 1700000
variable {V : Type} {A : Set (P V)} {d b t h : ℕ} {w x y q p : P V}
  {S R Y : List (P V)} {L : Test V}

/-- Algebraic expressions with a formal degree budget and an assigned scalar value. -/
inductive Expr (S : List (P V)) (e : P V → K) : ℕ → P V → K → Prop where
  | zero (n : ℕ) : Expr S e n 0 0
  | one (n : ℕ) : Expr S e n 1 1
  | var {z} (m : z ∈ S) : Expr S e 1 z (e z)
  | add {n f g a c} (l : Expr S e n f a) (r : Expr S e n g c) : Expr S e n (f+g) (a+c)
  | sub {n f g a c} (l : Expr S e n f a) (r : Expr S e n g c) : Expr S e n (f-g) (a-c)
  | mul {n m f g a c} (l : Expr S e n f a) (r : Expr S e m g c) :
      Expr S e (n+m) (f*g) (a*c)

variable {e : P V → K} {i j : ℕ} {a c : K}
lemma Expr.deg (f : Expr S e i p a) (s : Signs A d S) : p.totalDegree ≤ i := by
  induction f with
  | zero => simp
  | one => simp
  | var m => exact (s _ m).1
  | add _ _ l r => exact (totalDegree_add ..).trans (max_le l r)
  | sub _ _ l r => exact (totalDegree_sub ..).trans (max_le l r)
  | mul _ _ l r => exact bmul l r

def Sound (L : Test V) (w : P V) (S : List (P V)) (b : ℕ) (e : P V → K)
    (i : ℕ) (p : P V) (a : K) : Prop :=
  ∀ Z : List (P V), Z ⊆ S → Z.length + i ≤ b →
    L (w*(Z.prod*p)) = L w * ((Z.map e).prod*a)

lemma Expr.act (f : Expr S e i p a) (tst : Sound L w S b e j q c) :
    Sound L w S b e (i+j) (p*q) (a*c) := by
  induction f generalizing j q c with
  | zero => intro Z _ _;simp
  | one =>
    intro Z v z
    rw [one_mul,one_mul]
    exact tst Z v (by omega)
  | @var x m =>
    intro Z v z
    have g := tst (x::Z) (List.cons_subset.mpr ⟨m,v⟩) (by simp only [List.length_cons];omega)
    simp only [List.map_cons,List.prod_cons] at g
    convert g using 2 <;> ring
  | add _ _ l r =>
    intro Z v z
    rw [add_mul,mul_add,mul_add,map_add,l tst Z v z,r tst Z v z];ring
  | sub _ _ l r =>
    intro Z v z
    rw [sub_mul,mul_sub,mul_sub,map_sub,l tst Z v z,r tst Z v z];ring
  | mul _ _ l r =>
    rw [mul_assoc,mul_assoc,Nat.add_assoc]
    exact l (r tst)

lemma Expr.test (f : Expr S e i p a) (u : Pure L w S b e) (le : i ≤ b) :
    L (w*p) = L w * a := by
  have g : Sound L w S b e 0 1 1 := by
    intro Z v hZ;simpa using u.2 Z v hZ
  simpa using (f.act g) [] (by simp) (by simpa using le)

lemma exprEl (sub : Y ⊆ S) (n : ℕ) (e : P V → K) :
    Expr S e n (el Y n) (el (Y.map e) n) := by
  induction Y generalizing n with
  | nil => cases n with
    | zero => exact .one _
    | succ => exact .zero _
  | cons y Y ih =>
    obtain ⟨m,v⟩ := List.cons_subset.mp sub
    cases n with
    | zero => exact .one _
    | succ n =>
      rw [List.map_cons,el,el]
      apply Expr.add (ih v _)
      simpa only [Nat.add_comm 1] using (Expr.var (e:=e) m).mul (ih v n)

lemma pairSize (pa : Pair S j p) : 2*j ≤ S.length := by
  induction pa with
  | nil => omega
  | step seq _ ih => have l := seq.length_eq; simp only [List.length_cons] at l;omega

lemma exprPair (sub : Y ⊆ S) (pa : Pair Y j p) (e : P V → K) :
    ∃ a : K, Expr S e j p a := by
  induction pa with
  | nil => exact ⟨_,.one _⟩
  | @step B B' x y u j seq _ ih =>
    have m := List.Subset.trans seq.symm.subset sub
    simp only [List.cons_subset] at m
    obtain ⟨c,r⟩ := ih m.2.2
    exact ⟨_,by simpa only [Nat.add_comm 1] using
      ((Expr.var (e:=e) m.1).sub (.var m.2.1)).mul r⟩

end Sect211
end

/-! 5. The small residual case -/
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210
noncomputable section
namespace Sect211
set_option maxHeartbeats 1700000
variable {V : Type} {A : Set (P V)} {d b t h : ℕ} {w x y q p : P V}
  {S R Y : List (P V)} {L : Test V}

variable {e : P V → K} {j m : ℕ}
lemma finalOdd (u : Pure L w S b e) (pa : Pair R j p) (v : R ⊆ S)
    (len : R.length = b+2*j) (odd : b%2=1) (le : j ≤ b)
    (rows : ∀ n, n%2=1 → n ≤ b → el (R.map e) n = 0)
    (ne : L (w*p) ≠ 0) : False := by
  induction pa with
  | nil B =>
    have g := rows b odd le_rfl
    have c : (B.map e).length = b := by simp [len]
    rw [← c,elTop] at g
    have nz : ∀ T : List (P V), T ⊆ S → (T.map e).prod ≠ 0 := by
      intro T
      induction T with
      | nil => simp
      | cons z T ih =>
        intro sub
        obtain ⟨mem,hT⟩ := List.cons_subset.mp sub
        have f := u.1 z mem
        rw [List.map_cons,List.prod_cons]
        exact mul_ne_zero (fun hz => by simp [hz] at f) (ih hT)
    exact nz B v g
  | @step B B' x y p j seq part ih =>
    have eq := seq.length_eq
    simp only [List.length_cons] at eq
    have g := List.Subset.trans seq.symm.subset v
    simp only [List.cons_subset] at g
    obtain ⟨a,f⟩ := exprPair g.2.2 part e
    have h := ((Expr.var (e:=e) g.1).sub (.var g.2.1)).mul f
    rw [h.test u (by omega)] at ne
    have sum : e x + e y = 0 := by
      have k : (e x - e y)*(e x + e y)=0 := by
        linear_combination (u.1 x g.1) - (u.1 y g.2.1)
      exact (mul_eq_zero.mp k).resolve_left (fun z => ne (by rw [z,zero_mul,mul_zero]))
    apply ih g.2.2 (by omega) (by omega)
    · intro i oi li
      induction i using Nat.strong_induction_on with
      | ind i yi =>
        have a' := rows i oi li
        rw [elPerm (seq.map e), List.map_cons,List.map_cons] at a'
        match i with
        | 0 => omega
        | 1 => simpa only [el1,sum,add_zero] using a'
        | n+2 =>
          rw [el2,sum,zero_mul,add_zero,yi n (by omega) (by omega) (by omega),
            mul_zero,add_zero] at a'
          exact a'
    · rw [f.test u (by omega)]
      intro bad
      apply ne
      rw [mul_left_comm,bad,mul_zero]

lemma smallResidual (s : Signs A d S) (pa : Pair S j p)
    (len : S.length = m+2*j) (odd : m%2=1) (bd : w.totalDegree+(h+m) ≤ d)
    (cost : h ≤ j) (eq : 2*(j+1-h) < m) (blk : Block A d w S (j+1))
    (rows : OddRows A d w S (h+m)) : Dv A d (w*p) := by
  induction h generalizing w j S p with
  | zero =>
    simp only [Nat.sub_zero,Nat.zero_add] at eq rows bd
    by_contra nq
    obtain ⟨L,e,k,ne,u⟩ := condition s blk eq (by omega) nq
    have lw : L w ≠ 0 := by
      obtain ⟨a,f⟩ := exprPair (List.Subset.refl _) pa e
      rw [f.test u (by omega)] at ne
      exact fun z => ne (by rw [z,zero_mul])
    refine finalOdd u pa (List.Subset.refl _) len odd (by omega) ?_ ne
    intro i oi li
    have g := k _ (rows i oi li)
    rw [(exprEl (List.Subset.refl S) i e).test u li] at g
    exact (mul_eq_zero.mp g).resolve_left lw
  | succ h ih =>
    cases pa with
    | nil => omega
    | @step _ R x y p j seq part =>
      have g := seq.length_eq
      simp only [List.length_cons] at g
      have sg := s.restrict seq.symm.subset
      have sd := sg.restrict (show R ⊆ x::y::R from fun _ mr =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mr))
      have lo := lowSub (sg x (by simp)).1 (sg y (by simp)).1
      rw [← mul_assoc]
      have wx := bmul (le_refl w.totalDegree) lo
      refine ih sd part (by omega) (by omega) (by omega) (by omega) ?_ ?_
      · intro v pv;rw [mul_assoc];exact blk _ (.step seq pv)
      · exact peel s (b:=h+m) (by rw [show h+m+1=h+1+m by omega];exact rows) seq (by omega)

end Sect211
end

/-! 6. Replacement of matched two-edge blocks -/
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210
noncomputable section
namespace Sect211
set_option maxHeartbeats 1700000
variable {V : Type} {A : Set (P V)} {d b t h : ℕ} {w x y q p : P V}
  {S R Y : List (P V)} {L : Test V}

abbrev Groups (V : Type) := List (P V × P V)
def flat : Groups V → List (P V)
  | [] => []
  | (x,y)::g => x::y::flat g
def negG (g : Groups V) := g.map (fun z => (-z.1,-z.2))

variable {g g' : Groups V} {i j : ℕ}
@[simp] lemma flatNeg (g : Groups V) : flat (negG g) = (flat g).map Neg.neg := by
  induction g with
  | nil => rfl
  | cons z g ih =>
    obtain ⟨x,y⟩ := z
    change -x :: -y :: flat (negG g) = _
    rw [ih];rfl

/-- T truncated just before degree 2t, without its singleton. -/
def trunc : Groups V → ℕ → P V
  | _, 0 => 0
  | [], _+1 => 1
  | (x,y)::g, n+1 => trunc g (n+1) + (x*y-1)*trunc g n

lemma truncNeg (g : Groups V) (n : ℕ) : trunc (negG g) n = trunc g n := by
  induction g generalizing n with
  | nil => rfl
  | cons z g ih =>
    obtain ⟨x,y⟩ := z
    cases n with
    | zero => rfl
    | succ n =>
      change trunc ((-x,-y)::negG g) (n+1) = _
      rw [trunc,trunc,ih,ih,neg_mul_neg]

lemma truncExpr (sub : flat g ⊆ S) (e : P V → K) (n : ℕ) :
    ∃ a : K, Expr S e (2*n) (trunc g (n+1)) a := by
  induction g generalizing n with
  | nil => exact ⟨_,.one _⟩
  | cons z g ih =>
    obtain ⟨x,y⟩ := z
    simp only [flat,List.cons_subset] at sub
    obtain ⟨c,f⟩ := ih sub.2.2 n
    cases n with
    | zero =>
      simp only [trunc,mul_zero,add_zero]
      exact ⟨c,f⟩
    | succ n =>
      obtain ⟨a,v⟩ := ih sub.2.2 n
      have m := (((Expr.var (e:=e) sub.1).mul (.var sub.2.1)).sub (.one _)).mul v
      rw [show 1+1+2*n = 2*(n+1) by omega] at m
      exact ⟨_,f.add m⟩

lemma truncDeg (s : Signs A d (flat g)) (n : ℕ) :
    (trunc g (n+1)).totalDegree ≤ 2*n := by
  obtain ⟨_,f⟩ := truncExpr (List.Subset.refl (flat g)) (fun _ => 0) n
  exact f.deg s

/-- Oriented even blocks with equal sums, each letter squaring to 1. -/
inductive Match (A : Set (P V)) (d : ℕ) : Groups V → Groups V → Prop where
  | nil : Match A d [] []
  | step {x y z u : P V} {g g' : Groups V}
      (s : Signs A d [x,y]) (s' : Signs A d [z,u]) (eq : x+y=z+u)
      (r : Match A d g g') : Match A d ((x,y)::g) ((z,u)::g')

lemma Match.signs (a : Match A d g g') : Signs A d (flat g) ∧ Signs A d (flat g') := by
  induction a with
  | nil => simp [Signs,flat]
  | step s u _ _ ih =>
    constructor
    · intro x m
      simp only [flat,List.mem_cons] at m
      rcases m with rfl|rfl|mx
      · exact s _ (by simp)
      · exact s _ (by simp)
      · exact ih.1 _ mx
    · intro x m
      simp only [flat,List.mem_cons] at m
      rcases m with rfl|rfl|mx
      · exact u _ (by simp)
      · exact u _ (by simp)
      · exact ih.2 _ mx

lemma pairEq {z u : P V} (s : Signs A d [x,y]) (s' : Signs A d [z,u])
    (eq : x+y=z+u) : Dv A d (x*y-z*u) := by
  have v := minus ((s _ (by simp : x ∈ [x,y])).2.add (s y (by simp)).2)
    ((s' z (by simp)).2.add (s' u (by simp)).2)
  convert v using 1
  unfold H
  linear_combination (z+u+x+y)*(-1: P V) * eq +
    (x*y-z*u)* (three (V:=V))

lemma transMul {z u : P V} {a c : ℕ}
    (l : Dv A d (x-y)) (r : Dv A d (z-u))
    (dx : x.totalDegree ≤ a) (dy : y.totalDegree ≤ a)
    (dz : z.totalDegree ≤ c) (du : u.totalDegree ≤ c)
    (bd : a+c ≤ d) : Dv A d (x*z-y*u) := by
  have v := times l z ((Nat.add_le_add dz ((totalDegree_sub ..).trans (max_le dx dy))).trans (by omega))
  have w' := times r y ((Nat.add_le_add dy ((totalDegree_sub ..).trans (max_le dz du))).trans bd)
  convert v.add w' using 1;ring

lemma pd (s : Signs A d [x,y]) : (x*y).totalDegree ≤ 2 :=
  bmul (s x (by simp)).1 (s y (by simp)).1

lemma Match.elEq (a : Match A d g g') (n : ℕ) (le : n ≤ d) :
    Dv A d (el (flat g) n - el (flat g') n) := by
  induction a generalizing n with
  | nil => rw [sub_self]; exact .zero
  | @step x y z u g g' s s' eq r ih =>
    simp only [flat]
    match n with
    | 0 => rw [el0,el0,sub_self];exact .zero
    | 1 => rw [el1,el1,eq,add_sub_add_right_eq_sub];exact ih _ le
    | i+2 =>
      have lo := lowAdd (s x (by simp)).1 (s y (by simp)).1
      have m := times (ih (i+1) (by omega)) (x+y)
        ((Nat.add_le_add lo ((totalDegree_sub ..).trans (max_le (elDeg r.signs.1 (i+1))
          (elDeg r.signs.2 _)))).trans (by omega))
      have l := transMul (pairEq s s' eq) (ih i (by omega)) (pd s) (pd s')
        (elDeg r.signs.1 _) (elDeg r.signs.2 _) (by omega)
      rw [el2,el2,← eq]
      convert ((ih (i+2) le).add m).add l using 1;ring

lemma Match.truncEq (a : Match A d g g') (n : ℕ) (le : 2*n ≤ d) :
    Dv A d (trunc g (n+1)-trunc g' (n+1)) := by
  induction a generalizing n with
  | nil => rw [sub_self]; exact .zero
  | @step x y z u g g' s s' eq r ih =>
    cases n with
    | zero =>
      simp only [trunc,mul_zero,add_zero]
      exact ih 0 le
    | succ n =>
      have e : Dv A d (x*y-1-(z*u-1)) := by
        rw [sub_sub_sub_cancel_right];exact pairEq s s' eq
      have m := transMul e (ih n (by omega))
        ((totalDegree_sub ..).trans (max_le (pd s) (by simp)))
        ((totalDegree_sub ..).trans (max_le (pd s') (by simp)))
        (truncDeg r.signs.1 n) (truncDeg r.signs.2 n) (by omega)
      rw [trunc,trunc]
      convert (ih _ le).add m using 1;ring

end Sect211
end

/-! 7. Pairing-independent truncation -/
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210
noncomputable section
namespace Sect211
set_option maxHeartbeats 1700000
variable {V : Type} {A : Set (P V)} {d b t h : ℕ} {w x y q p : P V}
  {S R Y : List (P V)} {L : Test V}

variable {e : P V → K} {g g' : Groups V} {i j : ℕ}
lemma Pair.append (pa : Pair S j p) (R : List (P V)) : Pair (S++R) j p := by
  induction pa with
  | nil => exact .nil _
  | step seq _ ih => exact .step (seq.append_right R) ih

lemma Pair.perm (pa : Pair S j p) (eq : S.Perm R) : Pair R j p := by
  cases pa with
  | nil => exact .nil _
  | step seq part => exact .step (eq.symm.trans seq) part

def Avoid (S : List (P V)) (e : P V → K) (j : ℕ) (Y : List (P V)) : Prop :=
  ∀ p a, Pair Y j p → Expr S e j p a → a = 0

lemma Avoid.drop (av : Avoid S e j (R++Y)) : Avoid S e j Y := by
  intro p a pa f
  exact av p a ((pa.append R).perm List.perm_append_comm) f

lemma truncExact (sub : flat g ⊆ S) (sq : ∀ z ∈ S, e z ^ 2 = 1)
    (av : Avoid S e (j+1) (flat g)) :
    Expr S e (2*j) (trunc g (j+1)) ((flat g).map e).prod := by
  induction g generalizing j with
  | nil => exact .one _
  | cons z g ih =>
    obtain ⟨x,y⟩ := z
    simp only [flat,List.cons_subset] at sub
    have rest : Avoid S e (j+1) (flat g) := Avoid.drop (R:=[x,y]) av
    have f := ih sub.2.2 rest
    have l := Expr.var (e:=e) sub.1
    have r := Expr.var (e:=e) sub.2.1
    have m := (l.mul r).sub (.one _)
    have down (ne : e x ≠ e y) : Avoid S e j (flat g) := by
      intro p a pa ex
      have v := av _ _ (.step (List.Perm.refl _) pa)
        (by simpa only [Nat.add_comm 1] using (l.sub r).mul ex)
      exact (mul_eq_zero.mp v).resolve_left (sub_ne_zero.mpr ne)
    rw [flat,List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,trunc]
    by_cases ne : e x = e y
    · have unity : e x * e y = 1 := by rw [ne,← pow_two,sq y sub.2.1]
      rw [← mul_assoc,unity,one_mul]
      cases j with
      | zero =>
        simp only [trunc,mul_zero,add_zero]
        exact f
      | succ n =>
        obtain ⟨a,g'⟩ := truncExpr sub.2.2 e n
        have t' := m.mul g'
        rw [unity,sub_self,zero_mul,show 1+1+2*n=2*(n+1) by omega] at t'
        simpa only [add_zero] using f.add t'
    · cases j with
      | zero =>
        exact False.elim (one_ne_zero (down ne _ _ (.nil _) (.one _)))
      | succ n =>
        have g' := m.mul (ih sub.2.2 (down ne))
        rw [show 1+1+2*n=2*(n+1) by omega] at g'
        convert f.add g' using 1
        ring

lemma evalShort (u : Pure L (1:P V) S b e) (k : Kills A d L)
    (blk : Block A d 1 S (j+1)) (le : 1+2*j ≤ b)
    (eq : S.Perm (x::flat g)) :
    L (x*trunc g (j+1)) = L 1 * (S.map e).prod := by
  obtain ⟨m,sub⟩ := List.cons_subset.mp eq.symm.subset
  by_cases z : L 1 = 0
  · obtain ⟨a,f⟩ := truncExpr sub e j
    have v := ((Expr.var m).mul f).test u le
    simpa only [one_mul,z,zero_mul] using v
  have av : Avoid S e (j+1) (flat g) := by
    intro p a pa f
    have g' := k _ (blk p ((pa.append [x]).perm (List.perm_append_comm.trans eq.symm)))
    rw [f.test u (by omega)] at g'
    exact (mul_eq_zero.mp g').resolve_left z
  have v := ((Expr.var m).mul (truncExact sub u.1 av)).test u le
  rw [one_mul] at v
  rw [(eq.map e).prod_eq,List.map_cons,List.prod_cons]
  exact v

lemma rePair (s : Signs A d S) (blk : Block A d 1 S (j+1)) (le : 2*(j+1) < d)
    (l : S.Perm (x::flat g)) (r : S.Perm (y::flat g')) :
    Dv A d (x*trunc g (j+1)-y*trunc g' (j+1)) := by
  by_contra nq
  obtain ⟨L,e,k,ne,u⟩ := condition s blk le (by simp) nq
  apply ne
  rw [map_sub,evalShort u k blk (by omega) l,evalShort u k blk (by omega) r,sub_self]

lemma shortUnit (s : Signs A d (x::flat g)) (blk : Block A d 1 (x::flat g) (j+1))
    (le : 2*(j+1) < d) (z : Dv A d (x*trunc g (j+1))) : Dv A d 1 := by
  by_contra nq
  obtain ⟨L,e,k,ne,u⟩ := condition s blk le (by simp) nq
  have y' := k _ z
  rw [evalShort u k blk (by omega) (List.Perm.refl _)] at y'
  have nz : ∀ Y : List (P V), Y ⊆ x::flat g → (Y.map e).prod ≠ 0 := by
    intro Y
    induction Y with
    | nil => simp
    | cons y Y ih =>
      intro sub
      obtain ⟨m,v⟩ := List.cons_subset.mp sub
      have f := u.1 y m
      rw [List.map_cons,List.prod_cons]
      exact mul_ne_zero (fun hy => by simp [hy] at f) (ih v)
  exact mul_ne_zero ne (nz _ (List.Subset.refl _)) y'

end Sect211
end

/-! 8. Odd cyclic strips -/
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210
noncomputable section
namespace Sect211
set_option maxHeartbeats 1700000
variable {V : Type} {A : Set (P V)} {d b t h : ℕ} {w x y q p : P V}
  {S R Y : List (P V)} {L : Test V}

variable {j k r : ℕ} {a : ℕ → P V} {g g' : ℕ → Groups V}

/-- The witness on an ordinary odd cycle needs only the edge signs and their sum. -/
theorem drain (s : Signs A d S) (pa : Pair S j p) (len : S.length=2*j+1)
    (zrow : Dv A d (w*el S 1)) (bd : w.totalDegree+j+2 ≤ d) :
    Dv A d (w*p) := by
  induction pa generalizing w with
  | nil B =>
    cases B with
    | nil => simp at len
    | cons x T =>
      have t' : T = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at len; omega)
      subst T
      obtain ⟨lx,hx⟩ := s x (by simp)
      simp only [el,zero_add,mul_one] at zrow
      have m := times zrow x
        ((Nat.add_le_add lx (bmul le_rfl lx)).trans (by omega))
      have v := times hx w ((Nat.add_le_add le_rfl (hh lx)).trans (by omega))
      convert minus m v using 1;unfold H;ring
  | @step B B' x y v j seq part ih =>
    have sg := s.restrict seq.symm.subset
    have sd := sg.restrict (show B' ⊆ x::y::B' from fun _ mr =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mr))
    obtain ⟨lx,hx⟩ := sg x (by simp)
    obtain ⟨ly,hy⟩ := sg y (by simp)
    have l := seq.length_eq
    simp only [List.length_cons] at l
    have lo := lowSub lx ly
    have z := bmul (le_refl w.totalDegree) lo
    rw [← mul_assoc]
    apply ih sd (by omega) _ (by omega)
    have m := times zrow (x-y) ((Nat.add_le_add lo (bmul le_rfl (elDeg s 1))).trans (by omega))
    rw [elPerm seq,el1] at m
    have v' := times (minus hx hy) w
      ((Nat.add_le_add le_rfl ((totalDegree_sub ..).trans (max_le (hh lx) (hh ly)))).trans (by omega))
    convert minus m v' using 1; unfold H;ring

/-- At each seam a fixed singleton and blocks of two successive oriented edges. -/
structure Strip (A : Set (P V)) (d k r : ℕ) (a : ℕ → P V)
    (g g' : ℕ → Groups V) : Prop where
  single : ∀ i, Low (a i) ∧ Dv A d (H (a i))
  front : ∀ i, Match A d (g (i+1)) (g' i)
  rev : ∀ i, (a i::flat (g i)).Perm ((a (i+1)::flat (g' i)).map Neg.neg)
  len : ∀ i, (flat (g i)).length = 2*r
  wrapA : ∀ i, a (i+k) = a i
  wrapG : ∀ i, g (i+k) = g i

def cycle (a : ℕ → P V) (g : ℕ → Groups V) (i : ℕ) := a i::flat (g i)

lemma Strip.signs (m : Strip A d k r a g g') (i : ℕ) : Signs A d (cycle a g i) := by
  intro x hx
  have v := (m.rev i).mem_iff.mp hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp v
  have l : Low y ∧ Dv A d (H y) := by
    rcases List.mem_cons.mp hy with rfl|hy
    · exact m.single _
    · exact (m.front i).signs.2 _ hy
  exact ⟨by simpa [Low] using l.1,by simpa [H] using l.2⟩

lemma Strip.rows (m : Strip A d k r a g g') (ok : k%2=1) (i : ℕ) :
    OddRows A d 1 (cycle a g i) d := by
  intro n on' le
  rw [one_mul]
  apply vanish ok (fun z => el (cycle a g z) n) (by intro z;rw [cycle,cycle,m.wrapA,m.wrapG]) _ i
  intro z
  have e := m.front z
  have neg : (-1:P V)^n = -1 := by
    rw [show n = 2*(n/2)+1 by omega,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul]
  change Dv A d (el (a z::flat (g z)) n + el (a (z+1)::flat (g (z+1))) n)
  rw [elPerm (m.rev z), elNeg, neg, neg_one_mul]
  cases n with
  | zero => omega
  | succ n =>
    have v := times (e.elEq n (by omega)) (a (z+1))
      ((Nat.add_le_add (m.single _).1
        ((totalDegree_sub ..).trans (max_le (elDeg e.signs.1 _) (elDeg e.signs.2 _)))).trans (by omega))
    rw [el,el]
    convert (e.elEq _ le).add v using 1;ring

lemma Strip.short (m : Strip A d k r a g g') (ok : k%2=1) (bd : 2*(j+1) < d)
    (blk : ∀ i, Block A d 1 (cycle a g i) (j+1)) : Dv A d 1 := by
  have step (i) : Dv A d (a i*trunc (g i) (j+1)+a (i+1)*trunc (g (i+1)) (j+1)) := by
    have alt : (cycle a g i).Perm (-a (i+1)::flat (negG (g' i))) := by
      rw [flatNeg];exact m.rev i
    have v := rePair (m.signs i) (blk i) bd (List.Perm.refl _) alt
    rw [truncNeg] at v
    have e := m.front i
    have z := times (e.truncEq j (by omega)) (a (i+1))
      ((Nat.add_le_add (m.single _).1
        ((totalDegree_sub ..).trans (max_le (truncDeg e.signs.1 j)
          (truncDeg e.signs.2 j)))).trans (by omega))
    convert v.add z using 1;ring
  have z := vanish ok (fun i => a i*trunc (g i) (j+1))
    (by intro i;rw [m.wrapA,m.wrapG]) step 0
  exact shortUnit (m.signs 0) (blk 0) bd z

theorem stripUpper (m : Strip A (r+2) k r a g g') (ok : k%2=1) : Dv A (r+2) 1 := by
  have desc (u j : ℕ) (eq : j+u=r) : ∀ i, Block A (r+2) 1 (cycle a g i) j := by
    induction u generalizing j with
    | zero =>
      intro i p pa
      have f := m.rows ok i
      exact drain (m.signs i) pa (by rw [cycle,List.length_cons,m.len];omega) (f 1 (by decide) (by omega)) (by simp;omega)
    | succ u ih =>
      have high := ih (j+1) (by omega)
      intro i p pa
      by_cases big : 2*(j+1) < r+2
      · have z := m.short ok big high
        obtain ⟨_,fp⟩ := exprPair (List.Subset.refl _) pa (fun _ => 0)
        have l := fp.deg (m.signs i)
        rw [mul_comm];exact times z p (by simp;omega)
      · let b := 2*u+3
        let h := r+2-b
        have hb : h+b=r+2 := by unfold h b;omega
        refine smallResidual (m.signs i) pa (h:=h) (m:=b)
          (by rw [cycle,List.length_cons,m.len]; unfold b;omega)
          (by unfold b;omega) (by simp [hb]) (by unfold h b;omega)
          (by unfold h b;omega) (high i) ?_
        rw [hb]
        exact m.rows ok i
  have g0 := desc r 0 (by omega) 0 1 (.nil _)
  rwa [mul_one] at g0

end Sect211
end

/-! 9. Realization in generalized Mycielski graphs -/
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210
noncomputable section
namespace Sect211
set_option maxHeartbeats 1700000
variable {V : Type} {A : Set (P V)} {d b t h : ℕ} {w x y q p : P V}
  {S R Y : List (P V)} {L : Test V}

variable {k n : ℕ} {a c f g : ℕ → P V}

def groups (a c : ℕ → P V) : ℕ → P V → Groups V
  | 0, z => [(c 0-a 0,z-c 0)]
  | i+1, z => (c (i+1)-a i,z-c (i+1))::negG (groups a c i (a (i+1)))

lemma groupLen (a c : ℕ → P V) (i : ℕ) (z : P V) :
    (flat (groups a c i z)).length = 2*(i+1) := by
  induction i generalizing z with
  | zero => rfl
  | succ i ih =>
    simp only [groups,flat,flatNeg,List.length_cons,List.length_map,ih];omega

lemma mirror (a c : ℕ → P V) (n : ℕ) (x y : P V) :
    ((a n-y)::flat (groups a c n x)).Perm
      (((c n-x)::flat (groups c a n y)).map Neg.neg) := by
  induction n generalizing x y with
  | zero =>
    simp only [groups,flat,List.map_cons,List.map_nil,neg_sub]
    exact (List.Perm.swap ..).trans (((List.Perm.swap ..).cons _).trans (List.Perm.swap ..))
  | succ i ih =>
    have e := (ih (a (i+1)) (c (i+1))).map Neg.neg
    simp only [List.map_map,Function.comp_def,neg_neg,
      List.map_cons,neg_sub] at e
    simp only [groups,flat,flatNeg,List.map_cons,List.map_map,Function.comp_def,neg_neg,
      neg_sub]
    exact ((List.Perm.swap ..).cons _).trans (((e.cons _).cons _).trans
      ((List.Perm.swap ..).trans ((List.Perm.swap ..).cons _)))

lemma invSigns (s : Signs A d [x,y]) : Signs A d [-x,-y] := by
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · obtain ⟨l,v⟩ := s x (by simp)
    exact ⟨by simpa [Low] using l,by simpa [H] using v⟩
  · obtain ⟨l,v⟩ := s y (by simp)
    exact ⟨by simpa [Low] using l,by simpa [H] using v⟩

lemma invMatch {G G' : Groups V} (h : Match A d G G') :
    Match A d (negG G) (negG G') := by
  induction h with
  | nil => exact .nil
  | step u v e _ ih =>
    exact .step (invSigns u) (invSigns v)
      (by simpa only [neg_add] using congrArg Neg.neg e) ih

def Neigh (A : Set (P V)) (d : ℕ) (a c : ℕ → P V) (n : ℕ) : Prop :=
  ∀ i, i ≤ n → Dv A d (H (c i - a (i-1))) ∧ Dv A d (H (a i - c (i-1)))

lemma halves (la : ∀ i, Low (a i)) (lc : ∀ i, Low (c i))
    (nb : Neigh A d a c n) (lx : Low x) (tx : Dv A d (H (x-c n))) :
    Signs A d [c n-a (n-1),x-c n] := by
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact ⟨lowSub (lc _) (la _),(nb n le_rfl).1⟩
  · exact ⟨lowSub lx (lc _),tx⟩

lemma makeMatch (la : ∀ i, Low (a i)) (lc : ∀ i, Low (c i)) (lf : ∀ i, Low (f i))
    (nc : Neigh A d a c n) (nf : Neigh A d a f n)
    (lx : Low x) (tc : Dv A d (H (x-c n))) (tf : Dv A d (H (x-f n))) :
    Match A d (groups a c n x) (groups a f n x) := by
  induction n generalizing x with
  | zero => exact .step (halves la lc nc lx tc) (halves la lf nf lx tf) (by ring) .nil
  | succ n ih =>
    exact .step (halves la lc nc lx tc) (halves la lf nf lx tf) (by ring)
      (invMatch (ih (fun i h => nc i (by omega)) (fun i h => nf i (by omega))
        (la _) (nc (n+1) le_rfl).2 (nf (n+1) le_rfl).2))

theorem walkStrip {u : ℕ → ℕ → P V} (wlk : Walk A d k n u)
    (top : ∀ i, Dv A d (H (u n i))) :
    Strip A d k (n+1) (u n)
      (fun i => groups (fun t => u t i) (fun t => u t (i+1)) n 0)
      (fun i => groups (fun t => u t (i+1)) (fun t => u t i) n 0) := by
  refine ⟨fun i => ⟨wlk.low _ _,top i⟩,?_,?_,fun i => groupLen _ _ _ _,wlk.wrap _,?_⟩
  · intro i
    refine makeMatch (fun _ => wlk.low _ _) (fun _ => wlk.low _ _) (fun _ => wlk.low _ _)
      (fun t h => ⟨wlk.left t h _,wlk.right t h _⟩)
      (fun t h => ⟨wlk.right t h _,wlk.left t h _⟩) (by simp [Low]) ?_ ?_
    · simpa [H] using top (i+1+1)
    · simpa [H] using top i
  · intro i
    simpa only [sub_zero] using mirror (fun t => u t i) (fun t => u t (i+1)) n 0 0
  · intro i
    rw [show i+k+1=i+1+k by omega]
    simp only [wlk.wrap]

theorem allLayers (k r : ℕ) (hk : 3 ≤ k) (odd : k%2=1) (hr : 1 ≤ r) :
    PC3Refutable (color3System (genMycielski k r)) (r+2) := by
  cases r with
  | zero => omega
  | succ n =>
    obtain ⟨_,u,v⟩ := build k n (n+1+2) hk (by omega)
    exact stripUpper (walkStrip u v) odd

theorem thirteenSix :
    PC3Refutable (color3System (genMycielski 13 6)) 8 :=
  allLayers 13 6 (by decide) (by decide) (by decide)

end Sect211
end

/-! 10. Consequences and audit -/
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210
noncomputable section
namespace Sect211
set_option maxHeartbeats 1700000
variable {V : Type} {A : Set (P V)} {d b t h : ℕ} {w x y q p : P V}
  {S R Y : List (P V)} {L : Test V}

/-- No normalized dual functional survives the linear budget. -/
theorem noMoment (k r : ℕ) (hk : 3 ≤ k) (odd : k%2=1) (hr : 1 ≤ r)
    (T : Test (Fin (r*k+1))) (kill : Kills (color3System (genMycielski k r)) (r+2) T) :
    T 1 = 0 :=
  kill _ (allLayers k r hk odd hr)

/-- An exact lower-bound target. A normalized test is not required:
    detection of any row of bounded degree suffices. -/
theorem detect_iff (A : Set (P V)) (d : ℕ) :
    (¬ PC3Refutable A d) ↔
      ∃ (L : Test V) (p : P V), Kills A d L ∧ p.totalDegree ≤ d ∧ L p ≠ 0 := by
  constructor
  · intro no
    obtain ⟨_,st,L,m,v⟩ := (stable_iff _ _).mp no
    exact ⟨L,1,fun _ hp => stable_sound st hp L m,by simp,by rw [v];exact one_ne_zero⟩
  · rintro ⟨L,p,k,hp,ne⟩ ref
    have g := k _ (times (show Dv A d 1 from ref) p (by simpa using hp))
    rw [mul_one] at g; exact ne g

theorem witness (s : Signs A d S) {j : ℕ} (pa : Pair S j p) (len : S.length = 2*j+1)
    (sum0 : el S 1 = 0) (bd : j+2 ≤ d) : Dv A d p := by
  have g := drain (w:=1) s pa len (by rw [sum0,mul_zero]; exact .zero) (by simpa using bd)
  rwa [one_mul] at g

#check condition
#print axioms condition
#check witness
#print axioms witness
#check stripUpper
#print axioms stripUpper
#check Sect211.allLayers
#print axioms Sect211.allLayers
#check thirteenSix
#print axioms thirteenSix
#check noMoment
#print axioms noMoment
#check detect_iff
#print axioms detect_iff

end Sect211
end

