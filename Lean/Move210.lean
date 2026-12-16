import Five210
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column
noncomputable section
namespace Sect210
variable {V : Type} {A : Set (P V)} {d k n : ℕ} {f : ℕ → ℕ → P V}
set_option maxHeartbeats 2300000

def edgeSign (s w : P V) := s*Q w-w
def turn (s t : P V) := 1+s*t-(s*t)^2

variable {s w t : P V}

lemma de (hs : Low s) (hw : Low w) : (edgeSign s w).totalDegree ≤ 3 :=
  db (dm hs (qq hw)) (hw.trans (by decide))
lemma dt (hs : Low s) (ht : Low t) : (turn s t).totalDegree ≤ 4 :=
  db ((dp (d1.trans (by decide)) (dm hs ht)).trans (by decide))
     ((totalDegree_pow ..).trans (by have := dm hs ht;omega))

lemma anti (hd : 3 ≤ d) (hs : Low s) (hw : Low w)
    (fs : Dv A d (F s)) (fw : Dv A d (F w)) (e : Dv A d (H (s-w))) :
    Dv A d (edgeSign s w + edgeSign w s) := by
  convert dn (skew hd hs hw fs fw e) using 1
  unfold E edgeSign Q;ring

lemma squareEdge (hd : 6 ≤ d) (hs : Low s) (hw : Low w)
    (fw : Dv A d (F w)) (e : Dv A d (H (s-w))) :
    Dv A d (H (edgeSign s w)) := by
  have dm1 : (s^2*w+w).totalDegree ≤ 3 := dp (dm (ds hs) hw) (hw.trans (by decide))
  rw [show H (edgeSign s w) = (s^2*w+w)*F w - H w*H (s-w) by unfold H edgeSign Q F;ring]
  exact minus (times fw _ ((Nat.add_le_add dm1 (ff hw)).trans hd))
    (times e _ ((Nat.add_le_add (hh hw) (hh (lowSub hs hw))).trans (by omega)))

lemma pairEdge (hd : 6 ≤ d) (hs : Low s) (ht : Low t) (hw : Low w)
    (fw : Dv A d (F w)) (a : Dv A d (H (s-w))) (b : Dv A d (H (t-w))) :
    Dv A d (edgeSign s w*edgeSign t w - turn s t) := by
  have m : (s*t*w-t-s+w).totalDegree ≤ 3 :=
    dp (db (db (dm (dm hs ht) hw) (ht.trans (by decide))) (hs.trans (by decide))) (hw.trans (by decide))
  have l : (H w+t*w).totalDegree ≤ 2 := dp (hh hw) (dm ht hw)
  rw [show edgeSign s w*edgeSign t w-turn s t =
      (s*t*w-t-s+w)*F w-(H w+t*w)*H (s-w)+s^2*H (t-w) by
        unfold edgeSign Q turn H F
        linear_combination (-s*t*w^2+t*w^3-t*w+s^2*t*w)*(three (V:=V))]
  exact (minus (times fw _ ((Nat.add_le_add m (ff hw)).trans hd))
    (times a _ ((Nat.add_le_add l (hh (lowSub hs hw))).trans (by omega)))).add
    (times b _ ((Nat.add_le_add (ds hs) (hh (lowSub ht hw))).trans (by omega)))

lemma turnUnit (hd : 8 ≤ d) (hs : Low s) (ht : Low t)
    (fs : Dv A d (F s)) (ft : Dv A d (F t)) : Dv A d (H (turn s t)) := by
  have u : Dv A d (F (s*t)) := by
    rw [show F (s*t)=t^3*F s+s*F t by unfold F;ring]
    have t3 : (t^3).totalDegree ≤ 3 := (totalDegree_pow ..).trans (by unfold Low at ht;omega)
    exact (times fs _ ((Nat.add_le_add t3 (ff hs)).trans (by omega))).add
      (times ft _ ((Nat.add_le_add hs (ff ht)).trans (by omega)))
  have du : (F (s*t)).totalDegree ≤ 6 := db
    ((totalDegree_pow ..).trans (by have := dm hs ht;omega)) ((dm hs ht).trans (by decide))
  rw [show H (turn s t)=(s*t-2)*F (s*t) by unfold H turn F;ring]
  have dl : (s*t-2).totalDegree ≤ 2 := db (dm hs ht) (by rw [show (2 : P V)=1+1 by ring]; exact (dp d1 d1).trans (by decide))
  exact times u _ ((Nat.add_le_add dl du).trans hd)

lemma moveEdge (hd : 9 ≤ d) (hs : Low s) (ht : Low t) (hw : Low w)
    (ft : Dv A d (F t)) (fw : Dv A d (F w))
    (a : Dv A d (H (s-w))) (b : Dv A d (H (t-w))) :
    Dv A d (edgeSign s w*turn s t + edgeSign w t) := by
  have sq := squareEdge (by omega) hs hw fw a
  have pr := pairEdge (by omega) hs ht hw fw a b
  have dsq : (H (edgeSign s w)).totalDegree ≤ 6 :=
    db ((totalDegree_pow ..).trans (by have := de hs hw;omega)) (by simp)
  have dpr : (edgeSign s w*edgeSign t w-turn s t).totalDegree ≤ 6 :=
    db (dm (de hs hw) (de ht hw)) ((dt hs ht).trans (by decide))
  convert (minus (times sq (edgeSign t w) ((Nat.add_le_add (de ht hw) dsq).trans hd))
    (times pr (edgeSign s w) ((Nat.add_le_add (de hs hw) dpr).trans hd))).add
      (anti (by omega) ht hw ft fw b) using 1
  unfold H;ring
end Sect210
end
