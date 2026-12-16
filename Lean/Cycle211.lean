import Upper211

/-! Section 211. The ordinary odd cycle and consecutive moment orders.
    Pair witness credited to Finn-Fengming, OpenGoat discussion 222407. -/

/-! 1. A degree filtration on independent edge signs -/
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210
noncomputable section
namespace Ring211
set_option maxHeartbeats 1600000
variable {n r : ℕ} {t u : ℤ}

abbrev Box := ℕ → Bool × Bool
abbrev B := Box → K

def bit (i : Bool) : K := if i then 1 else -1
def x : B := fun p => bit (p 0).1
def y : B := fun p => bit (p 0).2
def D := x-y
def sh (a : B) : B := fun p => a (fun i => p (i+1))

def l : ℕ → B
  | 0 => 0
  | n+1 => sh (l n)+x+y

def w : ℕ → B
  | 0 => 1
  | n+1 => D * sh (w n)

def h (n : ℕ) : B := l n ^ 2-1
def pack (n : ℕ) (a b c e : B) : B :=
  sh a + l (n+1)*sh b + l (n+1)^2*sh c + D*sh e

/-- Fil n t is the space of degree at most t, using a basis adapted to l. -/
def Fil : ℕ → ℤ → B → Prop
  | 0, t, f => ∃ a : K, (t < 0 → a=0) ∧ f = fun _ => a
  | n+1, t, f => ∃ a b c e, Fil n t a ∧ Fil n (t-1) b ∧ Fil n (t-2) c ∧
      Fil n (t-1) e ∧ f = pack n a b c e

variable {a b c e f g : B}
@[simp] lemma sh0 : sh 0 = 0 := rfl
@[simp] lemma sh1 : sh 1 = 1 := rfl
@[simp] lemma shAdd (a b : B) : sh (a+b) = sh a + sh b := rfl
@[simp] lemma shMul (a b : B) : sh (a*b) = sh a * sh b := rfl
@[simp] lemma shNeg (a : B) : sh (-a) = -sh a := rfl
@[simp] lemma shSub (a b : B) : sh (a-b) = sh a - sh b := rfl
@[simp] lemma shPow (a : B) (j : ℕ) : sh (a^j) = (sh a)^j := rfl
@[simp] lemma shTwo : sh 2 = 2 := rfl
lemma cub (f : B) : f^3 = f := by
  funext p; exact (show ∀ z : K, z^3=z by decide) (f p)
lemma xx : x^2 = 1 := by
  funext p;exact (show ∀ z : Bool, bit z ^ 2=1 by decide) (p 0).1
lemma yy : y^2 = 1 := by
  funext p;exact (show ∀ z : Bool, bit z ^ 2=1 by decide) (p 0).2
lemma dl (n : ℕ) : D*l (n+1) = D*sh (l n) := by
  unfold D;rw [l];linear_combination xx - yy
lemma dl2 (n : ℕ) : D*l (n+1)^2 = D*(sh (l n))^2 := by
  rw [pow_two,pow_two,← mul_assoc,dl, mul_right_comm D,dl,mul_assoc]
lemma dd (n : ℕ) : D^2=1-(l (n+1)-sh (l n))^2 := by
  have threeB : (3:B) = 0 := by funext p;exact (show (3:K)=0 by decide)
  unfold D;rw [l];linear_combination 2*xx+2*yy+threeB

lemma inj0 (n : ℕ) (p : pack n a b c e = 0) :
    a=0 ∧ b=0 ∧ c=0 ∧ e=0 := by
  have v : ∀ A B C E L : K,
      A+(L+1+1)*B+(L+1+1)^2*C+(1-1)*E=0 →
      A+(L+1+ -1)*B+(L+1+ -1)^2*C+(1- -1)*E=0 →
      A+(L+ -1+1)*B+(L+ -1+1)^2*C+(-1-1)*E=0 →
      A+(L+ -1+ -1)*B+(L+ -1+ -1)^2*C+(-1- -1)*E=0 →
      A=0 ∧ B=0 ∧ C=0 ∧ E=0 := by decide
  have test (q : Box) : a q=0 ∧ b q=0 ∧ c q=0 ∧ e q=0 := by
    let add (i j : Bool) : Box
      | 0 => (i,j)
      | n+1 => q n
    exact v _ _ _ _ (l n q) (congrFun p (add true true)) (congrFun p (add true false))
      (congrFun p (add false true)) (congrFun p (add false false))
  exact ⟨funext fun q => (test q).1,funext fun q => (test q).2.1,
    funext fun q => (test q).2.2.1,funext fun q => (test q).2.2.2⟩

lemma inj {a' b' c' e' : B} (p : pack n a b c e = pack n a' b' c' e') :
    a=a' ∧ b=b' ∧ c=c' ∧ e=e' := by
  have j : pack n (a-a') (b-b') (c-c') (e-e') = 0 := by
    rw [← sub_eq_zero] at p
    convert p using 1; simp only [pack,shSub];ring
  simpa only [sub_eq_zero] using inj0 n j

lemma decomp (p : Fil (n+1) t (pack n a b c e)) :
    Fil n t a ∧ Fil n (t-1) b ∧ Fil n (t-2) c ∧ Fil n (t-1) e := by
  rw [Fil] at p
  obtain ⟨_,_,_,_,u,v,z,g,j⟩ := p
  obtain ⟨rfl,rfl,rfl,rfl⟩ := inj j
  exact ⟨u,v,z,g⟩

lemma constFil (k : K) (t : ℤ) (u : t < 0 → k=0) (n : ℕ) :
    Fil n t (fun _ => k) := by
  induction n generalizing k t with
  | zero => exact ⟨k,u,rfl⟩
  | succ n ih =>
    rw [Fil]
    refine ⟨_,0,0,0,ih k t u,ih 0 _ (fun _ => rfl),ih 0 _ (fun _ => rfl),
      ih 0 _ (fun _ => rfl),?_⟩
    simp only [pack,sh0,mul_zero,add_zero];rfl

lemma fz (n : ℕ) (t : ℤ) : Fil n t 0 := constFil 0 t (fun _ => rfl) n
lemma fo (n : ℕ) (t : ℤ) (u : 0 ≤ t) : Fil n t 1 := constFil 1 t (by omega) n

lemma Fil.zero (p : Fil n t f) (u : t<0) : f=0 := by
  induction n generalizing t f with
  | zero =>
    obtain ⟨a,e,rfl⟩ := p
    rw [e u];rfl
  | succ n ih =>
    rw [Fil] at p
    obtain ⟨a,b,c,e,i,j,k,m,rfl⟩ := p
    simp [ih i u,ih j (by omega),ih k (by omega),ih m (by omega),pack]

lemma Fil.up (p : Fil n t f) (v : t ≤ u) : Fil n u f := by
  induction n generalizing t u f with
  | zero =>
    obtain ⟨a,e,rfl⟩ := p
    exact ⟨a,fun z => e (by omega),rfl⟩
  | succ n ih =>
    rw [Fil] at p ⊢
    obtain ⟨a,b,c,e,i,j,k,m,rfl⟩ := p
    exact ⟨_,_,_,_,ih i v,ih j (by omega),ih k (by omega),ih m (by omega),rfl⟩

lemma Fil.add (p : Fil n t f) (q : Fil n t g) : Fil n t (f+g) := by
  induction n generalizing t f g with
  | zero =>
    obtain ⟨a,e,rfl⟩ := p
    obtain ⟨b,j,rfl⟩ := q
    exact ⟨a+b,fun z => by rw [e z,j z,add_zero],rfl⟩
  | succ n ih =>
    rw [Fil] at p q ⊢
    obtain ⟨a,b,c,e,i,j,k,m,rfl⟩ := p
    obtain ⟨a',b',c',e',i',j',k',m',rfl⟩ := q
    refine ⟨_,_,_,_,ih i i',ih j j',ih k k',ih m m',?_⟩
    simp only [pack,shAdd];ring

lemma Fil.neg (p : Fil n t f) : Fil n t (-f) := by
  induction n generalizing t f with
  | zero =>
    obtain ⟨a,e,rfl⟩ := p
    exact ⟨-a,fun z => by rw [e z,neg_zero],rfl⟩
  | succ n ih =>
    rw [Fil] at p ⊢
    obtain ⟨a,b,c,e,i,j,k,m,rfl⟩ := p
    refine ⟨_,_,_,_,ih i,ih j,ih k,ih m,?_⟩
    simp only [pack,shNeg];ring

end Ring211
end

/-! 2. Multiplication, compression, separation -/
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210
noncomputable section
namespace Ring211
set_option maxHeartbeats 1600000
variable {n r : ℕ} {t u : ℤ}

variable {a b c e f g : B}

def Act (n : ℕ) (v : B) := ∀ {t : ℤ} {f : B}, Fil n t f → Fil n (t+1) (v*f)
lemma act0 (n : ℕ) : Act n 0 := by intro t f _;rw [zero_mul];exact fz _ _
lemma Act.add (p : Act n f) (q : Act n g) : Act n (f+g) := by
  intro t z h';rw [add_mul];exact (p h').add (q h')
lemma Act.neg (p : Act n f) : Act n (-f) := by
  intro t z h';rw [neg_mul];exact (p h').neg
lemma Act.sub (p : Act n f) (q : Act n g) : Act n (f-g) := by
  rw [sub_eq_add_neg];exact p.add q.neg
lemma Act.lift (p : Act n f) : Act (n+1) (sh f) := by
  intro t z h'
  rw [Fil] at h' ⊢
  obtain ⟨a,b,c,e,i,j,k,m,rfl⟩ := h'
  refine ⟨_,_,_,_,p i,(p j).up (by omega),(p k).up (by omega),(p m).up (by omega),?_⟩
  simp only [pack,shMul];ring

lemma actL (n : ℕ) : Act n (l n) := by
  induction n with
  | zero => exact act0 _
  | succ n ih =>
    intro t z h'
    rw [Fil] at h' ⊢
    obtain ⟨a,b,c,e,i,j,k,m,rfl⟩ := h'
    refine ⟨0,_,_,_,fz _ _,(i.add (k.up (by omega))).up (by omega),j.up (by omega),
      (ih m).up (by omega),?_⟩
    simp only [pack,sh0,shMul,shAdd]
    linear_combination (sh c)*cub (l (n+1)) + (sh e)*dl n

lemma actD (n : ℕ) : Act (n+1) D := by
  intro t z h'
  rw [Fil] at h' ⊢
  obtain ⟨a,b,c,e,i,j,k,m,rfl⟩ := h'
  have v : Act n (l n) := actL n
  have le := v m
  refine ⟨_,_,_,_,(m.up (by omega)).add ((v le).neg.up (by omega)),
    (le.add le).up (by omega),m.neg.up (by omega),
    ((i.add ((v j).up (by omega))).add ((v (v k)).up (by omega))).up (by omega),?_⟩
  simp only [pack,shAdd,shNeg,shMul]
  linear_combination (sh b)*dl n + (sh c)*dl2 n + (sh e)*dd n

lemma actX (n : ℕ) : Act (n+1) x := by
  have z : (3:B) = 0 := by funext p;exact (show (3:K)=0 by decide)
  have e : x = -(l (n+1) - sh (l n) + D) := by
    unfold D;rw [l];linear_combination x*z
  rw [e]
  intro t z' h'
  exact Act.neg (Act.add (Act.sub (actL (n+1)) (Act.lift (actL n))) (actD n)) h'

lemma hpack (n : ℕ) (a b c e : B) :
    h (n+1)*pack n a b c e = pack n (-a) 0 a (h n * e) := by
  simp only [h,pack,sh0,shNeg,shMul,shSub,shPow,sh1]
  linear_combination (sh b+l (n+1)*sh c)*cub (l (n+1)) + (sh e)*dl2 n

/-- No new row at budget r+1 is obtained by using a degree drop
    before multiplying. This is the dynamic part of the lower bound. -/
theorem compress (p : Fil n t f) (q : Fil n (t+1) (h n*f)) (bd : t < n) :
    ∃ g, Fil n (t-1) g ∧ h n*f=h n*g := by
  induction n generalizing t f with
  | zero =>
    have z := p.zero (by omega)
    exact ⟨0,fz _ _,by rw [z]⟩
  | succ n ih =>
    rw [Fil] at p
    obtain ⟨a,b,c,e,i,j,k,m,rfl⟩ := p
    rw [hpack] at q
    obtain ⟨_,_,v,u⟩ := decomp q
    obtain ⟨g,gf,eq⟩ := ih m (u.up (by omega)) (by omega)
    refine ⟨pack n a 0 0 g,?_,?_⟩
    · rw [Fil]; exact ⟨_,_,_,_,v.up (by omega),fz n _,fz n _,gf,rfl⟩
    · rw [hpack,hpack,eq]

theorem separate (p : Fil n ((n:ℤ)-1) f) (q : h n*f=w n) : False := by
  induction n generalizing f with
  | zero =>
    rw [p.zero (by decide),mul_zero,w] at q
    exact zero_ne_one q
  | succ n ih =>
    rw [Fil] at p
    obtain ⟨a,b,c,e,i,j,k,m,rfl⟩ := p
    have v : w (n+1) = pack n 0 0 0 (w n) := by simp [pack,w]
    rw [v,hpack] at q
    have g := (inj q).2.2.2
    exact ih (m.up (by omega)) g

end Ring211
end

/-! 3. The invariant for dynamic derivations -/
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210
noncomputable section
namespace Ring211
set_option maxHeartbeats 1600000
variable {n r : ℕ} {t u : ℤ}

variable {V : Type} {f : B} {A : Set (P V)} {z : V → B} {p : P V}
def image (z : V → B) (p : P V) : B := fun a => eval (fun v => z v a) p
@[simp] lemma imX (z : V → B) (i : V) : image z (X i) = z i := by funext a;simp [image]
@[simp] lemma im0 (z : V → B) : image z 0 = 0 := by funext a;simp [image]
@[simp] lemma im1 (z : V → B) : image z 1 = 1 := by funext a;simp [image]
@[simp] lemma imC (z : V → B) (k : K) : image z (C k) = fun _ => k := by funext a;simp [image]
@[simp] lemma imAdd (z : V → B) (p q : P V) : image z (p+q) = image z p + image z q := by
  funext a;simp [image]
@[simp] lemma imSub (z : V → B) (p q : P V) : image z (p-q) = image z p - image z q := by
  funext a;simp [image]
@[simp] lemma imMul (z : V → B) (p q : P V) : image z (p*q) = image z p * image z q := by
  funext a;simp [image]
@[simp] lemma imPow (z : V → B) (p : P V) (m : ℕ) : image z (p^m) = image z p ^m := by
  funext a;simp [image]

lemma imFil (low : ∀ i, Act n (z i)) (p : P V) : Fil n p.totalDegree (image z p) := by
  apply support_sum (fun q => Fil n p.totalDegree (image z q)) (by rw [im0];exact fz _ _)
    (by intro a b ha hb;rw [imAdd];exact ha.add hb) p
  rintro q hq ⟨m,c,rfl⟩
  refine Fil.up (t:=((monomial m c : P V).totalDegree : ℤ)) ?_ (by omega)
  apply induction_on_monomial (motive := fun q : P V => Fil n q.totalDegree (image z q))
  · intro k;rw [imC];exact constFil _ _ (by omega) _
  · intro q i ih
    by_cases e : q=0
    · rw [e,zero_mul,im0];exact fz _ _
    rw [mul_comm q,imMul,imX]
    have a := deg_of_mulX i e
    exact (low i ih).up (by omega)

lemma Fil.scale (v : Fil n t f) (k : K) : Fil n t ((fun _ : Box => k) * f) := by
  have cc : ∀ a : K, a=0 ∨ a=1 ∨ a= -1 := by decide
  rcases cc k with rfl|rfl|rfl
  · change Fil n t (0*f);rw [zero_mul];exact fz _ _
  · change Fil n t (1*f);rw [one_mul];exact v
  · change Fil n t (-1*f);rw [neg_one_mul];exact v.neg

lemma invariant (pos : 1 ≤ n) (low : ∀ i, Act n (z i))
    (ax : ∀ p ∈ A, image z p = 0 ∨ image z p = h n)
    (v : Dv A (n+1) p) : ∃ f, Fil n ((n:ℤ)-1) f ∧ image z p = h n * f := by
  induction v with
  | ax q _ =>
    rcases ax _ q with z'|z'
    · exact ⟨0,fz _ _,by rw [z',mul_zero]⟩
    · exact ⟨1,fo _ _ (by omega),by rw [z',mul_one]⟩
  | zero => exact ⟨0,fz _ _,by rw [im0,mul_zero]⟩
  | add _ _ u w' =>
    obtain ⟨f,a,e⟩ := u
    obtain ⟨g,b,j⟩ := w'
    exact ⟨_,a.add b,by rw [imAdd,e,j,mul_add]⟩
  | @smul k p _ ih =>
    obtain ⟨f,a,e⟩ := ih
    exact ⟨_,a.scale k,by rw [← C_mul',imMul,imC,e,mul_left_comm]⟩
  | @mulX i p _ bd ih =>
    by_cases eq : p=0
    · exact ⟨0,fz _ _,by rw [eq,mul_zero,im0,mul_zero]⟩
    obtain ⟨f,a,e⟩ := ih
    have j := deg_of_mulX i eq
    have t' := imFil low p
    rw [e] at t'
    obtain ⟨g,v,y'⟩ := compress a (t'.up (by omega)) (by omega)
    exact ⟨_,(low i v).up (by omega),by rw [imMul,imX,e,y',mul_left_comm]⟩

theorem localLower (pos : 1 ≤ n) (low : ∀ i, Act n (z i))
    (ax : ∀ p ∈ A, image z p = 0 ∨ image z p = h n)
    (hit : image z p = w n) : ¬ Dv A (n+1) p := by
  intro u
  obtain ⟨f,m,j⟩ := invariant pos low ax u
  exact separate m (j.symm.trans hit)

end Ring211
end

/-! 4. The actual finite odd cycle, parameterization and lower bound -/
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210
noncomputable section
namespace Ring211
set_option maxHeartbeats 1600000
variable {n r : ℕ} {t u : ℤ}

/-- The finite cycle on vertices 0,...,2n. -/
abbrev Vert (n : ℕ) := Fin (2*n+1)
def cgraph (n : ℕ) : SimpleGraph (Vert n) where
  Adj u v := u ≠ v ∧ (u.val+1 = v.val ∨ v.val+1 = u.val ∨
    (u.val=2*n ∧ v.val=0) ∨ (v.val=2*n ∧ u.val=0))
  symm := ⟨by
    intro u v hv
    rcases hv with ⟨m,e|e|e|e⟩
    · exact ⟨m.symm,.inr (.inl e)⟩
    · exact ⟨m.symm,.inl e⟩
    · exact ⟨m.symm,.inr (.inr (.inr e))⟩
    · exact ⟨m.symm,.inr (.inr (.inl e))⟩
  ⟩
  loopless := ⟨by intro a t; exact t.1 rfl⟩

abbrev sys (n : ℕ) := color3System (cgraph n)
def vtx (n i : ℕ) : Vert n := ⟨min i (2*n),by omega⟩
lemma val (i : ℕ) (le : i ≤ 2*n) : (vtx n i).val=i := min_eq_left le

/-- Add the last pair of edges, retaining the first 2n steps on the tail box. -/
def coord : ℕ → ℕ → B
  | 0, _ => 0
  | n+1, i => if i ≤ 2*n then sh (coord n i) else
      if i = 2*n+1 then sh (l n)+x else l (n+1)

def posn (n : ℕ) : Vert n → B := fun i => coord n i.val
lemma coordAct (n i : ℕ) : Act n (coord n i) := by
  induction n with
  | zero => intro t f p;exact act0 _ p
  | succ n ih =>
    rw [coord]
    split
    · intro t f p;exact Act.lift ih p
    split
    · intro t f p;exact Act.add (Act.lift (actL _)) (actX _) p
    · intro t f p;exact actL _ p

lemma first (n : ℕ) : coord n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [coord,ih]

lemma last (n : ℕ) : coord n (2*n)=l n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [coord,ite_eq_right (by omega),ite_eq_right (by omega)]

lemma edgeX (n : ℕ) : coord (n+1) (2*n+1)-coord (n+1) (2*n)=x := by
  rw [coord,ite_eq_right (by omega),ite_eq_left rfl,coord,ite_eq_left le_rfl,last]
  ring

lemma edgeY (n : ℕ) : coord (n+1) (2*n+1+1)-coord (n+1) (2*n+1)=y := by
  rw [show 2*n+1+1=2*(n+1) by omega,last,coord,ite_eq_right (by omega),ite_eq_left rfl,l]
  ring

lemma edgeNorm {i : ℕ} (le : i < 2*n) : (coord n (i+1)-coord n i)^2=1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : i < 2*n
    · rw [coord,ite_eq_left (by omega),coord,ite_eq_left (by omega),← shSub,← shPow,ih e,sh1]
    rcases (show i=2*n ∨ i=2*n+1 by omega) with rfl|rfl
    · rw [edgeX,xx]
    · rw [edgeY,yy]

lemma mapped (n : ℕ) : ∀ p ∈ sys n, image (posn n) p = 0 ∨ image (posn n) p = h n := by
  rintro _ (⟨i,rfl⟩|⟨i,j,⟨_,adj⟩,rfl⟩)
  · left;rw [imSub,imPow,imX,cub,sub_self]
  · simp only [imSub,imPow,imX,im1,posn]
    rcases adj with e|e|⟨a,b⟩|⟨a,b⟩
    · left;rw [← e,← neg_sub (coord n (i.val+1)),neg_sq,edgeNorm (by omega),sub_self]
    · left;rw [← e,edgeNorm (by omega),sub_self]
    · right;rw [a,b,last,first,sub_zero];rfl
    · right;rw [a,b,last,first,zero_sub,neg_sq];rfl

variable {V : Type}
def delta (u : ℕ → V) (i : ℕ) : P V := X (u (i+1))-X (u i)
def pf (u : ℕ → V) : ℕ → P V
  | 0 => 1
  | r+1 => (delta u (2*r)-delta u (2*r+1))*pf u r

lemma pfDeg (u : ℕ → V) (r : ℕ) : (pf u r).totalDegree ≤ r := by
  induction r with
  | zero => simp [pf]
  | succ r ih =>
    rw [pf]
    exact (Sect211.bmul (lowSub (show Low (delta u (2*r)) from subdeg ..)
      (show Low (delta u (2*r+1)) from subdeg ..)) ih).trans (by omega)

lemma hit (r : ℕ) (u : ℕ → V) (z : V → B)
    (ok : ∀ i, i ≤ 2*r → z (u i) = coord r i) : image z (pf u r) = w r := by
  induction r generalizing V u z with
  | zero => rw [pf,im1,w]
  | succ r ih =>
    have ht (m : ℕ) (le : m ≤ r) :
        image z (pf u m) = sh (image ((fun i => coord r i)) (pf id m)) := by
      induction m with
      | zero => simp [pf]
      | succ m ih' =>
        rw [pf,pf,imMul,ih' (by omega),imMul,shMul]
        have g (i : ℕ) (e : i ≤ 2*r) : z (u i) = sh (coord r i) := by
          rw [ok i (by omega),coord,ite_eq_left e]
        simp only [delta,imSub,imX,id_eq,shSub]
        rw [g (2*m+1) (by omega),g (2*m) (by omega),g (2*m+1+1) (by omega)]
    rw [pf,imMul,ht r le_rfl]
    simp only [delta,imSub,imX]
    rw [ok (2*r+1) (by omega),ok (2*r) (by omega),ok (2*r+1+1) (by omega),edgeX,edgeY]
    have a := ih (V:=ℕ) id (fun i => coord r i) (by intro i _; rfl)
    rw [a,w];rfl

def witness (n : ℕ) : P (Vert n) := pf (vtx n) n

theorem lower (n : ℕ) (pos : 1 ≤ n) : ¬ Dv (sys n) (n+1) (witness n) :=
  localLower pos (fun i => coordAct n i.val) (mapped n) (hit _ _ _ (by
    intro i h;rw [val _ h]))

end Ring211
end

/-! 5. Matching upper bound and a genuine coloring -/
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210
noncomputable section
namespace Ring211
set_option maxHeartbeats 1600000
variable {n r : ℕ} {t u : ℤ}

variable {V : Type} {A : Set (P V)} {d : ℕ}
def path (u : ℕ → V) (z : P V) : ℕ → List (P V)
  | 0 => [z]
  | r+1 => delta u (2*r)::delta u (2*r+1)::path u z r

lemma pp (u : ℕ → V) (z : P V) (r : ℕ) : Sect211.Pair (path u z r) r (pf u r) := by
  induction r with
  | zero => exact .nil _
  | succ r ih => exact .step (List.Perm.refl _) ih

lemma plen (u : ℕ → V) (z : P V) (r : ℕ) : (path u z r).length=2*r+1 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [path,List.length_cons,List.length_cons,ih];omega

lemma psum (u : ℕ → V) (z : P V) (r : ℕ) :
    Sect211.el (path u z r) 1 = X (u (2*r))-X (u 0)+z := by
  induction r with
  | zero => simp [path,Sect211.el]
  | succ r ih =>
    rw [path,Sect211.el1,ih]
    unfold delta
    rw [show 2*(r+1)=2*r+1+1 by omega];ring

lemma psigns (u : ℕ → V) (z : P V) (r : ℕ) (lz : Low z) (hz : Dv A d (H z))
    (e : ∀ i, i<2*r → Dv A d (H (delta u i))) : Sect211.Signs A d (path u z r) := by
  induction r with
  | zero =>
    intro a m; have s : a=z := by simpa [path] using m
    subst a;exact ⟨lz,hz⟩
  | succ r ih =>
    intro a m; rw [path] at m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨subdeg ..,e _ (by omega)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨subdeg ..,e _ (by omega)⟩
    exact ih (fun i j => e i (by omega)) a m

theorem upper (n : ℕ) (pos : 1 ≤ n) : Dv (sys n) (n+2) (witness n) := by
  let z := (X (vtx n 0)-X (vtx n (2*n)) : P (Vert n))
  have gt : Dv (sys n) (n+2) (H z) := by
    apply edgeD (cgraph n) _ (by omega)
    have j := val (n:=n) 0 (by omega)
    have k := val (n:=n) (2*n) le_rfl
    exact ⟨fun t => by have := congrArg Fin.val t;omega,.inr (.inr (.inr ⟨k,j⟩))⟩
  have ge (i) (hi : i<2*n) : Dv (sys n) (n+2) (H (delta (vtx n) i)) := by
    apply edgeD (cgraph n) _ (by omega)
    have j := val (n:=n) i (by omega)
    have k := val (n:=n) (i+1) (by omega)
    exact ⟨fun t => by have := congrArg Fin.val t;omega,.inr (.inl (by omega))⟩
  apply Sect211.witness (psigns _ z _ (subdeg ..) gt ge) (pp _ _ _) (plen ..) _ le_rfl
  rw [psum];unfold z;ring

def color (n : ℕ) (i : Vert n) : K :=
  if i.val=0 then 0 else if i.val%2=0 then -1 else 1

lemma proper (i j : Vert n) (a : (cgraph n).Adj i j) :
    (color n i - color n j)^2=1 := by
  obtain ⟨ne,ad⟩ := a
  have m : i.val ≠ j.val := fun e => ne (Fin.ext e)
  unfold color
  split_ifs <;> first | decide | omega

def actual (n : ℕ) : Test (Vert n) where
  toFun p := eval (color n) p
  map_add' := map_add _
  map_smul' := by
    intro c p
    rw [← C_mul',map_mul,eval_C];rfl

lemma good (n d : ℕ) : Kills (sys n) d (actual n) := by
  intro p hp
  change eval (color n) p = 0
  induction hp with
  | ax q _ =>
    rcases q with ⟨i,rfl⟩|⟨i,j,e,rfl⟩
    · rw [map_sub,map_pow,eval_X,(show ∀ z : K, z^3=z by decide) _,sub_self]
    · rw [map_sub,map_pow,map_sub,eval_X,eval_X,proper _ _ e,map_one,sub_self]
  | zero => exact map_zero _
  | add _ _ u v => rw [map_add,u,v,add_zero]
  | smul _ _ u => rw [← C_mul',map_mul,u,mul_zero]
  | mulX _ _ _ u => rw [map_mul,u,mul_zero]

lemma vanishSolution (n : ℕ) (pos : 1 ≤ n) : actual n (witness n) = 0 :=
  good n _ _ (upper n pos)

end Ring211
end

/-! 6. Adjacent-order separation and axiom audit -/
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210
noncomputable section
namespace Ring211
set_option maxHeartbeats 1600000
variable {n r : ℕ} {t u : ℤ}

variable {V : Type}
def Extends (A : Set (P V)) (d : ℕ) (L : Test V) : Prop :=
    ∃ M : Test V, Kills A (d+1) M ∧ ∀ p, p.totalDegree ≤ d → M p = L p

/-- Exact adjacent-budget degree drop on the actual finite ordinary odd cycle. -/
theorem critical (n : ℕ) (pos : 1 ≤ n) :
    (witness n).totalDegree ≤ n ∧ ¬ Dv (sys n) (n+1) (witness n) ∧
      Dv (sys n) (n+2) (witness n) :=
  ⟨pfDeg _ _,lower n pos,upper n pos⟩

def Split (n d : ℕ) : Prop :=
  ∃ L T : Test (Vert n), Kills (sys n) d L ∧ Kills (sys n) d T ∧
    L 1 = 1 ∧ T 1 = 1 ∧ L (witness n) = 0 ∧ T (witness n) = 1 ∧
    Extends (sys n) d L ∧ ¬ Extends (sys n) d T

theorem cycleSplit (n : ℕ) (pos : 1 ≤ n) : Split n (n+1) := by
  obtain ⟨bd,no,yes⟩ := critical n pos
  let E := space (sys n) (n+1)
  obtain ⟨R,u,v⟩ := LinearMap.exists_extend_of_notMem (K:=K) (V:=P (Vert n)) (p:=E)
    (v:=witness n) (V':=K) (0 : E →ₗ[K] K) (show witness n ∉ E from no) 1
  let T := R + (1-R 1) • actual n
  have ta (p) : T p = R p + (1-R 1)*actual n p := rfl
  have z : actual n 1 = 1 := map_one (eval (color n))
  have t1 : T 1 = 1 := by rw [ta,z];ring
  have tp : T (witness n) = 1 := by
    rw [ta,vanishSolution n pos,v,mul_zero,add_zero]
  refine ⟨actual n,T,good _ _,?_,z,t1,vanishSolution n pos,tp,
    ⟨actual n,good _ _,fun _ _ => rfl⟩,?_⟩
  · intro p hp
    have a : R p = 0 := DFunLike.congr_fun u ⟨p,hp⟩
    rw [ta,a,good n _ _ hp,mul_zero,add_zero]
  · rintro ⟨M,k,g⟩
    have bad := k _ yes
    rw [g _ (by omega),tp] at bad
    exact one_ne_zero bad

/-- The graph has 2(d-1)+1 = 2d-1 vertices and only quadratic and cubic inputs. -/
theorem everyOrder (d : ℕ) (pos : 2 ≤ d) : Split (d-1) d := by
  have e := cycleSplit (d-1) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)] at e

theorem C13 :
    ¬ Dv (sys 6) 7 (witness 6) ∧ Dv (sys 6) 8 (witness 6) ∧ Split 6 7 :=
  ⟨lower 6 (by decide),upper 6 (by decide),cycleSplit 6 (by decide)⟩

#check compress
#print axioms compress
#check invariant
#print axioms invariant
#check critical
#print axioms critical
#check cycleSplit
#print axioms cycleSplit
#check everyOrder
#print axioms everyOrder
#check C13
#print axioms C13

end Ring211
end

