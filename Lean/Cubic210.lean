import Walk210
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column
noncomputable section
namespace Sect210
variable {V : Type} {A : Set (P V)} {d k n : ℕ} {f : ℕ → ℕ → P V}
set_option maxHeartbeats 2300000

def E (s w : P V) := s*w^2
def B (s t : P V) := s^2*t-s*t^2
def L (s w : P V) := s - E s w

/-- The order of the levels for n+1 is obtained by prepending the new top
    to the reversal of the preceding list. W reads that path without storing it. -/
def W (f : ℕ → ℕ → P V) (i : ℕ) : ℕ → P V
  | 0 => f 0 i
  | m+1 => f (m+1) i + B (f (m+1) i) (f (m-1) i) + f m i - W f i m

lemma Wwrap (h : Walk A d k n f) (i m) : W f (i+k) m = W f i m := by
  induction m with
  | zero => simp only [W,h.wrap]
  | succ m ih => simp only [W,h.wrap,ih]

variable {s w t : P V}

lemma mulEdge (hd : 3 ≤ d) (hs : Low s) (hw : Low w) (e : Dv A d (H w)) :
    Dv A d (s*H w) := times e _ ((Nat.add_le_add hs (hh hw)).trans hd)

lemma skew (hd : 3 ≤ d) (hs : Low s) (hw : Low w)
    (fs : Dv A d (F s)) (fw : Dv A d (F w)) (e : Dv A d (H (s-w))) :
    Dv A d (E s w + E w s) := by
  rw [show E s w + E w s = F s + F w - (s+w)*H (s-w) by unfold E F H;ring]
  exact minus (fs.add fw) (mulEdge hd (lowAdd hs hw) (lowSub hs hw) e)

lemma across (hd : 3 ≤ d) (hs : Low s) (hw : Low w) (ht : Low t)
    (fs : Dv A d (F s)) (fw : Dv A d (F w))
    (a : Dv A d (H (s-w))) (b : Dv A d (H (t-w))) :
    Dv A d (s+B s t+w-L t w-L w s) := by
  rw [show s+B s t+w-L t w-L w s =
      t*H (s-w)-s*H (t-w)+(E s w+E w s) by unfold L E H B;ring]
  exact (minus (mulEdge hd ht (lowSub hs hw) a)
    (mulEdge hd hs (lowSub ht hw) b)).add (skew hd hs hw fs fw a)

/-- The boundary terms at any intermediate height. -/
theorem columnPair (h : Walk A d k n f) (hd : 3 ≤ d) (i m : ℕ) (hm : m ≤ n) :
    Dv A d (W f i m + W f (i+1) m -
      L (f (m-1) (i+1)) (f m i) - L (f (m-1) i) (f m (i+1))) := by
  induction m with
  | zero =>
    simp only [W,Nat.zero_sub,L]
    convert skew hd (h.low 0 i) (h.low 0 (i+1)) (h.field 0 i) (h.field 0 (i+1))
      (h.right 0 hm i) using 1
    ring
  | succ m ih =>
    have lt : m ≤ n := by omega
    have u := across hd (h.low (m+1) i) (h.low m (i+1)) (h.low (m-1) i)
      (h.field _ _) (h.field _ _) (h.right (m+1) hm i) (flipH (h.left m lt i))
    have v := across hd (h.low (m+1) (i+1)) (h.low m i) (h.low (m-1) (i+1))
      (h.field _ _) (h.field _ _) (h.left (m+1) hm i) (flipH (h.right m lt i))
    simp only [W,Nat.add_sub_cancel]
    convert minus (u.add v) (ih lt) using 1
    ring

theorem cubicAll (h : Walk A d k n f) (hd : 3 ≤ d) (odd : k%2=1)
    (top : ∀ i, Dv A d (H (f n i))) (i : ℕ) : Dv A d (W f i n) := by
  apply vanish odd (fun j => W f j n) (fun j => Wwrap h j n) _ i
  intro j
  have u := columnPair h hd j n le_rfl
  have v := mulEdge hd (h.low (n-1) (j+1)) (h.low n j) (top j)
  have w := mulEdge hd (h.low (n-1) j) (h.low n (j+1)) (top (j+1))
  convert minus (minus u v) w using 1
  unfold L E H
  ring

end Sect210
end
