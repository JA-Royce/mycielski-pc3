import Base209
/-! Two adjacent columns suffice to generate a cubic alternating row.
    Once that row vanishes, one column alone forces the base to be nonzero. -/
open MvPolynomial PEqualNP.ProofComplexity
noncomputable section
namespace Research209.Column
variable {V : Type} {G : SimpleGraph V}
abbrev D (G : SimpleGraph V) := PC3Derivable (color3System G) 6
def H (a : P V) := a^2 - 1
def F (a : P V) := a^3 - a
def Q (a : P V) := 1 - a^2
def S (b d : P V) := b + (1-b^2)*d
def R (a b c : P V) := a*c-c^2+b^2-a*b
def J (a b c d : P V) := S b d + a*R a b c

set_option maxHeartbeats 2200000
lemma cubic (a b c d w x y z : P V) :
    J a b c d + J w x y z =
      (c+x)*H (c-z) + (b+d)*H (d-y) + (a+b+y)*H (b-w) + (a+c+w)*H (a-x)
      - (a+b+x)*H (a-w) - (b+d+w)*H (b-y) - (b+y)*H d - (x+c)*H z
      - (a+c+z)*H (c-x) - F d := by
  unfold J S R F H
  linear_combination (a^2*x-a^2*w+b^2*w-b^2*y+d^2*y-c^2*x+c^2*z) * (three (V:=V))

variable {a b c d w x y z : P V}
abbrev Low (a : P V) := a.totalDegree ≤ 1
lemma lowAdd (ha : Low a) (hb : Low b) : Low (a+b) :=
  (totalDegree_add ..).trans (max_le ha hb)
lemma lowSub (ha : Low a) (hb : Low b) : Low (a-b) :=
  (totalDegree_sub ..).trans (max_le ha hb)
lemma hh (ha : Low a) : (H a).totalDegree ≤ 2 :=
  (totalDegree_sub ..).trans (max_le ((totalDegree_pow ..).trans (by unfold Low at ha; omega)) (by simp))
lemma ff (ha : Low a) : (F a).totalDegree ≤ 3 :=
  (totalDegree_sub ..).trans (max_le ((totalDegree_pow ..).trans (by unfold Low at ha; omega))
    (ha.trans (by decide)))
lemma qq (ha : Low a) : (Q a).totalDegree ≤ 2 :=
  (totalDegree_sub ..).trans (max_le (by simp) ((totalDegree_pow ..).trans (by unfold Low at ha; omega)))
lemma ss (hb : Low b) (hd : Low d) : (S b d).totalDegree ≤ 3 :=
  (totalDegree_add ..).trans (max_le (hb.trans (by decide)) ((totalDegree_mul ..).trans
    (Nat.add_le_add (qq hb) hd)))
lemma rr (ha : Low a) (hb : Low b) (hc : Low c) : (R a b c).totalDegree ≤ 2 :=
  (totalDegree_sub ..).trans (max_le ((totalDegree_add ..).trans
    (max_le ((totalDegree_sub ..).trans (max_le
      ((totalDegree_mul ..).trans (Nat.add_le_add ha hc))
      ((totalDegree_pow ..).trans (by unfold Low at hc; omega))))
      ((totalDegree_pow ..).trans (by unfold Low at hb; omega))))
    ((totalDegree_mul ..).trans (Nat.add_le_add ha hb)))

lemma opp (ha : Low a) (hb : Low b) (hc : Low c) (hd : Low d)
    (hw : Low w) (hx : Low x) (hy : Low y) (hz : Low z)
    (aw : D G (H (a-w))) (ax : D G (H (a-x))) (bw : D G (H (b-w)))
    (by' : D G (H (b-y))) (cx : D G (H (c-x)))
    (cz : D G (H (c-z))) (dy : D G (H (d-y)))
    (dd : D G (H d)) (zz : D G (H z)) (fd : D G (F d)) :
    D G (J a b c d + J w x y z) := by
  have m {u v : P V} (hu : Low u) (hv : Low v) (h : D G (H v)) :
      D G (u*H v) := times h u ((Nat.add_le_add hu (hh hv)).trans (by decide))
  rw [cubic]
  exact minus (minus (minus (minus (minus (minus
    ((((m (lowAdd hc hx) (lowSub hc hz) cz).add
       (m (lowAdd hb hd) (lowSub hd hy) dy)).add
       (m (lowAdd (lowAdd ha hb) hy) (lowSub hb hw) bw)).add
       (m (lowAdd (lowAdd ha hc) hw) (lowSub ha hx) ax))
       (m (lowAdd (lowAdd ha hb) hx) (lowSub ha hw) aw))
       (m (lowAdd (lowAdd hb hd) hw) (lowSub hb hy) by'))
       (m (lowAdd hb hy) hd dd))
       (m (lowAdd hx hc) hz zz))
       (m (lowAdd (lowAdd ha hc) hz) (lowSub hc hx) cx)) fd

/-- Filtering the cubic by 1-a². No substitution of a Boolean value for a. -/
theorem force (ha : Low a) (hb : Low b) (hc : Low c) (hd : Low d)
    (fa : D G (F a)) (fb : D G (F b)) (ed : D G (H d))
    (j : D G (J a b c d)) : D G (H a) := by
  have dr := rr ha hb hc
  have dj : (J a b c d).totalDegree ≤ 3 :=
    (totalDegree_add ..).trans (max_le (ss hb hd) ((totalDegree_mul ..).trans (Nat.add_le_add ha dr)))
  have q := qq ha
  have sq : D G (Q a * S b d) := by
    rw [show Q a * S b d = Q a * J a b c d + R a b c * F a by unfold J Q F; ring]
    exact (times j _ ((Nat.add_le_add q dj).trans (by decide))).add
      (times fa _ ((Nat.add_le_add dr (ff ha)).trans (by decide)))
  have qb : D G (Q a*b^2) := by
    rw [show Q a*b^2 = b*(Q a*S b d) + (Q a*d)*F b by unfold S F; ring]
    exact (times sq _ (Nat.add_le_add hb ((totalDegree_mul ..).trans (Nat.add_le_add q (ss hb hd))))).add
      (times fb _ (Nat.add_le_add ((totalDegree_mul ..).trans (Nat.add_le_add q hd)) (ff hb)))
  have dq : (Q a*b^2).totalDegree ≤ 4 :=
    (totalDegree_mul ..).trans (Nat.add_le_add q ((totalDegree_pow ..).trans (show 2*b.totalDegree ≤ 2 by unfold Low at hb; omega)))
  have eq : D G (Q a*(b+d)) := by
    rw [show Q a*(b+d) = Q a*S b d + d*(Q a*b^2) by unfold S; ring]
    exact sq.add (times qb _ ((Nat.add_le_add hd dq).trans (by decide)))
  have de : (Q a*(b+d)).totalDegree ≤ 3 :=
    (totalDegree_mul ..).trans (Nat.add_le_add q (lowAdd hb hd))
  rw [show H a = Q a*H d + b*(Q a*(b+d)) - d*(Q a*(b+d)) - Q a*b^2 by unfold H Q; ring]
  exact minus (minus ((times ed _ ((Nat.add_le_add q (hh hd)).trans (by decide))).add
    (times eq _ ((Nat.add_le_add hb de).trans (by decide))))
    (times eq _ ((Nat.add_le_add hd de).trans (by decide)))) qb

lemma alt (ha : Low a) (hb : Low b) (ea : D G (H a)) (eb : D G (H b))
    (e : D G (H (a-b))) : D G (a+b) := by
  have g : D G (a*b+1) := by
    rw [show a*b+1 = H (a-b) - H a - H b by
      unfold H; linear_combination (a*b) * (three (V:=V))]
    exact minus (minus e ea) eb
  have h : (a*b+1).totalDegree ≤ 2 :=
    (totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans (Nat.add_le_add ha hb)) (by simp))
  rw [show a+b = a*(a*b+1)-b*H a by unfold H; ring]
  exact minus (times g _ ((Nat.add_le_add ha h).trans (by decide)))
    (times ea _ ((Nat.add_le_add hb (hh ha)).trans (by decide)))

end Research209.Column
end
