import Move210
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column
noncomputable section
namespace Sect210
variable {V : Type} {A : Set (P V)} {d k n : ℕ} {f : ℕ → ℕ → P V}
set_option maxHeartbeats 2300000

def prod (f : ℕ → ℕ → P V) (i : ℕ) : ℕ → P V
  | 0 => 1
  | m+1 => turn (f (m+1) i) (f (m-1) i)*prod f i m

def endpoint (f : ℕ → ℕ → P V) (m i j : ℕ) :=
  edgeSign (f m i) (f (m-1) j)

lemma endDeg (h : Walk A d k n f) (m i j) : (endpoint f m i j).totalDegree ≤ 3 :=
  de (h.low _ _) (h.low _ _)
lemma prodDeg (h : Walk A d k n f) (i m) : (prod f i m).totalDegree ≤ 4*m := by
  induction m with
  | zero => simp [prod]
  | succ m ih =>
    rw [prod]
    exact (dm (dt (h.low _ _) (h.low _ _)) ih).trans (by omega)
lemma prodWrap (h : Walk A d k n f) (i m) : prod f (i+k) m = prod f i m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [prod,h.wrap,ih]

lemma swapPair {x y p q : P V} {m : ℕ}
    (hd : 9+m ≤ d) (dx : x.totalDegree ≤ 3) (dy : y.totalDegree ≤ 3)
    (dp' : p.totalDegree ≤ m) (dq : q.totalDegree ≤ m)
    (hx : Dv A d (H x)) (hy : Dv A d (H y))
    (eq : Dv A d (x*p+y*q)) : Dv A d (y*p+x*q) := by
  have xx : (H x).totalDegree ≤ 6 :=
    db ((totalDegree_pow ..).trans (by omega)) (by simp)
  have yy : (H y).totalDegree ≤ 6 :=
    db ((totalDegree_pow ..).trans (by omega)) (by simp)
  have s := times eq (x*y) ((Nat.add_le_add (dm dx dy) (dp (dm dx dp') (dm dy dq))).trans (by omega))
  have a := times hx (y*p) ((Nat.add_le_add (dm dy dp') xx).trans (by omega))
  have b := times hy (x*q) ((Nat.add_le_add (dm dx dq) yy).trans (by omega))
  convert minus (minus s a) b using 1
  unfold H;ring

lemma shiftPair (h : Walk A d k n f) (m i j : ℕ) (hd : 9+4*m ≤ d)
    (a : Dv A d (H (f (m+1) i - f m j))) (b : Dv A d (H (f m j - f (m-1) i))) :
    Dv A d (endpoint f (m+1) i j*prod f i (m+1)+endpoint f m j i*prod f i m) := by
  have mv := moveEdge (by omega) (h.low (m+1) i) (h.low (m-1) i) (h.low m j)
    (h.field _ _) (h.field _ _) a (flipH b)
  have z := dm (de (h.low (m+1) i) (h.low m j)) (dt (h.low (m+1) i) (h.low (m-1) i))
  have v := dp z ((de (h.low m j) (h.low (m-1) i)).trans (by decide))
  convert times mv (prod f i m) ((Nat.add_le_add (prodDeg h i m) v).trans (by omega)) using 1
  simp only [endpoint,prod,Nat.add_sub_cancel]
  ring

/-- Linear-degree recurrence. The column product costs four per added level.
    The edge factors needed to swap the two columns have constant degree. -/
theorem pairRec (h : Walk A d k n f) (m i : ℕ) (hm : m ≤ n) (hd : 4*m+5 ≤ d) :
    Dv A d (endpoint f m i (i+1)*prod f i m + endpoint f m (i+1) i*prod f (i+1) m) := by
  induction m with
  | zero =>
    simp only [prod,mul_one,endpoint,Nat.zero_sub]
    exact anti (by omega) (h.low _ _) (h.low _ _) (h.field _ _) (h.field _ _) (h.right 0 hm i)
  | succ m ih =>
    have le : m ≤ n := by omega
    have r := h.right m le i
    have l := h.left m le i
    have e := swapPair (by omega) (endDeg h m i (i+1)) (endDeg h m (i+1) i)
      (prodDeg h i m) (prodDeg h (i+1) m)
      (squareEdge (by omega) (h.low _ _) (h.low _ _) (h.field _ _) r)
      (squareEdge (by omega) (h.low _ _) (h.low _ _) (h.field _ _) l)
      (ih le (by omega))
    have u := shiftPair h m i (i+1) (by omega) (h.right (m+1) hm i) l
    have v := shiftPair h m (i+1) i (by omega) (h.left (m+1) hm i) r
    convert minus (u.add v) e using 1
    ring

lemma release (h : Walk A d k n f) (hd : 4*n+5 ≤ d) (i j)
    (a : Dv A d (H (f n i - f (n-1) j))) (t : Dv A d (H (f n i))) :
    Dv A d (endpoint f n i j*prod f i n - f n i*prod f i n) := by
  have u := mulEdge (by omega) (h.low (n-1) j) (h.low n i) t
  have v := skew (by omega) (h.low n i) (h.low (n-1) j) (h.field _ _) (h.field _ _) a
  have z : Dv A d (endpoint f n i j - f n i) := by
    convert minus u v using 1
    unfold endpoint edgeSign Q E H;ring
  have dz := db (endDeg h n i j) ((h.low n i).trans (by decide))
  convert times z (prod f i n) ((Nat.add_le_add (prodDeg h i n) dz).trans (by omega)) using 1
  ring

lemma unwind (h : Walk A d k n f) (hd : 4*n+5 ≤ d) (i m) (hm : m ≤ n)
    (p : Dv A d (prod f i m)) : PC3Refutable A d := by
  induction m with
  | zero => exact p
  | succ m ih =>
    have u := turnUnit (by omega) (h.low (m+1) i) (h.low (m-1) i) (h.field _ _) (h.field _ _)
    have e := dt (h.low (m+1) i) (h.low (m-1) i)
    have e2 : (H (turn (f (m+1) i) (f (m-1) i))).totalDegree ≤ 8 :=
      db ((totalDegree_pow ..).trans (by omega)) (by simp)
    apply ih (by omega)
    convert minus (times p _ ((Nat.add_le_add e (prodDeg h i (m+1))).trans (by omega)))
      (times u _ ((Nat.add_le_add (prodDeg h i m) e2).trans (by omega))) using 1
    rw [prod]; unfold H; ring

theorem walkUpper (h : Walk A d k n f) (hd : 4*n+5 ≤ d) (odd : k%2=1)
    (top : ∀ i, Dv A d (H (f n i))) : PC3Refutable A d := by
  have line (i) : Dv A d (f n i*prod f i n + f n (i+1)*prod f (i+1) n) := by
    convert minus (minus (pairRec h n i le_rfl hd)
      (release h hd i (i+1) (h.right n le_rfl i) (top i)))
      (release h hd (i+1) i (h.left n le_rfl i) (top (i+1))) using 1
    ring
  have vanish0 := vanish odd (fun i => f n i*prod f i n)
    (by intro i; simp only [h.wrap,prodWrap h]) line 0
  apply unwind h hd 0 n le_rfl
  have l := h.low n 0
  have e := prodDeg h 0 n
  convert minus (times vanish0 _ ((Nat.add_le_add l (dm l e)).trans (by omega)))
    (times (top 0) _ ((Nat.add_le_add e (hh l)).trans (by omega))) using 1
  unfold H;ring

theorem allLayers (k r : ℕ) (hk : 3 ≤ k) (odd : k%2=1) (hr : 1 ≤ r) :
    PC3Refutable (color3System (genMycielski k r)) (4*r+1) := by
  cases r with
  | zero => omega
  | succ n =>
    obtain ⟨_,h,t⟩ := build k n (4*(n+1)+1) hk (by omega)
    exact walkUpper h (by omega) odd t

end Sect210
end
