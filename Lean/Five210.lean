import Cubic210
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column
noncomputable section
namespace Sect210
variable {V : Type} {A : Set (P V)} {d k n : ℕ} {f : ℕ → ℕ → P V}
set_option maxHeartbeats 2300000

def T (a c e : P V) := c + Q c*e + c^2*a - c*a^2
def R5 (a b d : P V) := d^2-b*d+a*b-a^2
def J5 (a b c d e : P V) := b*R5 a b d - T a c e
variable {a b c u v x y : P V}
lemma dm {p q : P V} {i j : ℕ} (h : p.totalDegree ≤ i) (g : q.totalDegree ≤ j) :
    (p*q).totalDegree ≤ i+j := (totalDegree_mul ..).trans (Nat.add_le_add h g)
lemma ds (ha : Low a) : (a^2).totalDegree ≤ 2 :=
  (totalDegree_pow ..).trans (by unfold Low at ha;omega)
lemma dp {p q : P V} {i : ℕ} (h : p.totalDegree ≤ i) (g : q.totalDegree ≤ i) :
    (p+q).totalDegree ≤ i := (totalDegree_add ..).trans (max_le h g)
lemma db {p q : P V} {i : ℕ} (h : p.totalDegree ≤ i) (g : q.totalDegree ≤ i) :
    (p-q).totalDegree ≤ i := (totalDegree_sub ..).trans (max_le h g)
lemma d1 : (1 : P V).totalDegree ≤ 1 := by simp

theorem force5 (ha : Low a) (hb : Low b) (hc : Low c) (hx : Low x) (hy : Low y)
    (fa : Dv A 7 (F a)) (fb : Dv A 7 (F b)) (fc : Dv A 7 (F c))
    (ey : Dv A 7 (H y)) (j : Dv A 7 (J5 a b c x y)) : Dv A 7 (H b) := by
  have dt : (T a c y).totalDegree ≤ 3 :=
    db (dp (dp (hc.trans (by decide)) (dm (qq hc) hy)) (dm (ds hc) ha)) (dm hc (ds ha))
  have dr : (R5 a b x).totalDegree ≤ 2 := db (dp (db (ds hx) (dm hb hx)) (dm ha hb)) (ds ha)
  have dj : (J5 a b c x y).totalDegree ≤ 3 := db (dm hb dr) dt
  have pb := qq hb
  have qc := qq hc
  have pt : Dv A 7 (Q b*T a c y) := by
    rw [show Q b*T a c y = -(Q b*J5 a b c x y)-R5 a b x*F b by unfold J5 Q F;ring]
    exact minus (dn (times j _ ((Nat.add_le_add pb dj).trans (by decide))))
      (times fb _ ((Nat.add_le_add dr (ff hb)).trans (by decide)))
  have pqe : Dv A 7 (Q b*Q c*y) := by
    rw [show Q b*Q c*y = Q c*(Q b*T a c y) + Q b*(1-c*y+c*a-a^2)*F c by unfold T Q F;ring]
    have dl : (1-c*y+c*a-a^2).totalDegree ≤ 2 :=
      db (dp (db (d1.trans (by decide)) (dm hc hy)) (dm hc ha)) (ds ha)
    exact (times pt _ (Nat.add_le_add qc (dm pb dt))).add
      (times fc _ (Nat.add_le_add (dm pb dl) (ff hc)))
  have pq : Dv A 7 (Q b*Q c) := by
    rw [show Q b*Q c = y*(Q b*Q c*y)-(Q b*Q c)*H y by unfold H;ring]
    exact minus (times pqe _ ((Nat.add_le_add hy (dm (dm pb qc) hy)).trans (by decide)))
      (times ey _ ((Nat.add_le_add (dm pb qc) (hh hy)).trans (by decide)))
  have pl : Dv A 7 (Q b*(c+a-c*a^2)) := by
    rw [show Q b*(c+a-c*a^2)=Q b*T a c y+(a-y)*(Q b*Q c) by unfold T Q;ring]
    exact pt.add (times pq _ ((Nat.add_le_add (lowSub ha hy) (dm pb qc)).trans (by decide)))
  have pa2 : Dv A 7 (Q b*a^2) := by
    rw [show Q b*a^2 = a*(Q b*(c+a-c*a^2)) + (Q b*c)*F a by unfold F;ring]
    have ll : (c+a-c*a^2).totalDegree ≤ 3 := db ((lowAdd hc ha).trans (by decide)) (dm hc (ds ha))
    exact (times pl _ ((Nat.add_le_add ha (dm pb ll)).trans (by decide))).add
      (times fa _ ((Nat.add_le_add (dm pb hc) (ff ha)).trans (by decide)))
  have sum : Dv A 7 (Q b*(c+a)) := by
    rw [show Q b*(c+a)=Q b*(c+a-c*a^2)+c*(Q b*a^2) by ring]
    exact pl.add (times pa2 _ ((Nat.add_le_add hc (dm pb (ds ha))).trans (by decide)))
  have pa : Dv A 7 (Q b*a) := by
    rw [show Q b*a=a*(Q b*a^2)-Q b*F a by unfold F;ring]
    exact minus (times pa2 _ ((Nat.add_le_add ha (dm pb (ds ha))).trans (by decide)))
      (times fa _ ((Nat.add_le_add pb (ff ha)).trans (by decide)))
  have pc : Dv A 7 (Q b*c) := by
    rw [show Q b*c=Q b*(c+a)-Q b*a by ring]
    exact minus sum pa
  rw [show H b= -(c*(Q b*c)+Q b*Q c) by unfold H Q;ring]
  exact dn ((times pc _ ((Nat.add_le_add hc (dm pb hc)).trans (by decide))).add pq)


lemma selector (ha : Low a) (hb : Low b) (hu : Low u) (hv : Low v)
    (fa : Dv A 7 (F a)) (fu : Dv A 7 (F u))
    (eb : Dv A 7 (H b)) (ev : Dv A 7 (H v))
    (au : Dv A 7 (H (a-u))) (av : Dv A 7 (H (a-v))) (ub : Dv A 7 (H (u-b))) :
    Dv A 7 (S a b + S u v) := by
  have r := minus av ev
  have s := minus ub eb
  rw [show S a b+S u v=(a+u-b-v)*H (a-u)+(v+u)*(H (a-v)-H v)
      +(b+a)*(H (u-b)-H b)-a*H v-u*H b-F a-F u by unfold H F S;linear_combination (a*v^2+b^2*u) * (three (V:=V))]
  exact minus (minus (minus (minus
    (((mulEdge (by decide) (lowSub (lowSub (lowAdd ha hu) hb) hv) (lowSub ha hu) au).add
    (times r _ ((Nat.add_le_add (lowAdd hv hu) (db (hh (lowSub ha hv)) (hh hv))).trans (by decide)))).add
    (times s _ ((Nat.add_le_add (lowAdd hb ha) (db (hh (lowSub hu hb)) (hh hb))).trans (by decide))))
    (mulEdge (by decide) ha hv ev)) (mulEdge (by decide) hu hb eb)) fa) fu

lemma finish5 (ha : Low a) (hb : Low b) (fa : Dv A 7 (F a)) (eb : Dv A 7 (H b))
    (s : Dv A 7 (S a b)) : PC3Refutable A 7 := by
  have a2 : Dv A 7 (a^2) := by
    rw [show a^2=a*S a b+b*F a by unfold S F;ring]
    exact (times s _ ((Nat.add_le_add ha (ss ha hb)).trans (by decide))).add
      (times fa _ ((Nat.add_le_add hb (ff ha)).trans (by decide)))
  have ab : Dv A 7 (a+b) := by
    rw [show a+b=S a b+b*a^2 by unfold S;ring]
    exact s.add (times a2 _ ((Nat.add_le_add hb (ds ha)).trans (by decide)))
  unfold PC3Refutable
  rw [show (1 : P V)=a^2+(b-a)*(a+b)-H b by unfold H;ring]
  exact minus (a2.add (times ab _ ((Nat.add_le_add (lowSub hb ha) (lowAdd ha hb)).trans (by decide)))) eb

theorem fiveWalk (h : Walk A 7 k 4 f) (odd : k%2=1) (top : ∀ i, Dv A 7 (H (f 4 i))) :
    PC3Refutable A 7 := by
  have j (i) : Dv A 7 (J5 (f 0 i) (f 1 i) (f 2 i) (f 3 i) (f 4 i)) := by
    have rel := cubicAll h (by decide) odd top i
    convert minus (mulEdge (by decide) (h.low 2 i) (h.low 4 i) (top i)) rel using 1
    simp only [W, Nat.reduceSub]
    unfold J5 T Q R5 H B
    ring
  have e (i) := force5 (h.low 0 i) (h.low 1 i) (h.low 2 i) (h.low 3 i) (h.low 4 i)
      (h.field _ _) (h.field _ _) (h.field _ _) (top i) (j i)
  have s := vanish odd (fun i => S (f 0 i) (f 1 i)) (by intro i; simp only [h.wrap])
    (fun i => selector (h.low 0 i) (h.low 1 i) (h.low 0 (i+1)) (h.low 1 (i+1))
      (h.field _ _) (h.field _ _) (e i) (e (i+1)) (h.right 0 (by decide) i)
      (flipH (h.left 1 (by decide) i)) (flipH (h.right 1 (by decide) i)))
  exact finish5 (h.low 0 0) (h.low 1 0) (h.field _ _) (e 0) (s 0)

theorem gm5 (k : ℕ) (hk : 3 ≤ k) (odd : k%2=1) :
    PC3Refutable (color3System (genMycielski k 5)) 7 := by
  obtain ⟨_,h,t⟩ := build k 4 7 hk (by decide)
  exact fiveWalk h odd t

theorem gm115 : PC3Refutable (color3System (genMycielski 11 5)) 7 :=
  gm5 11 (by decide) (by decide)

end Sect210
end
