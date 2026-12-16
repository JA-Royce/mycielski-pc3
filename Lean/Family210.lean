import Raise210
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column
noncomputable section
namespace Sect210.Grid
open I
set_option maxHeartbeats 2200000

def point : I → K
 | a => 0
 | b => 1
 | c => 0
 | d => -1
 | e => -1

theorem model (p : P I) (h : p ∈ localSystem) : aeval point p = 0 := by
  rcases h with ⟨i,rfl⟩|rfl|rfl
  · simp only [F,map_sub,map_pow,aeval_X];cases i <;> decide
  · simp only [H,map_sub,map_pow,map_one,aeval_X];decide
  · simp only [colJ,J5,T,R5,Q,map_add,map_mul,map_sub,map_pow,map_one,aeval_X];decide

theorem baseDeg (p : P I) (h : p ∈ localSystem) : p.totalDegree ≤ 3 := by
  have l (i : I) : Low (X i : P I) := by unfold Low;simp
  rcases h with ⟨i,rfl⟩|rfl|rfl
  · exact ff (l _)
  · exact (hh (l _)).trans (by decide)
  · have dt : (T (X a) (X c) (X e) : P I).totalDegree ≤ 3 :=
      db (dp (dp ((l c).trans (by decide)) (dm (qq (l c)) (l e))) (dm (ds (l c)) (l a))) (dm (l c) (ds (l a)))
    have dr : (R5 (X a) (X b) (X d) : P I).totalDegree ≤ 2 :=
      db (dp (db (ds (l d)) (dm (l b) (l d))) (dm (l a) (l b))) (ds (l a))
    exact db (dm (l b) dr) dt

def sys (t : ℕ) := shifts e localSystem t
def target (t : ℕ) : P I := X e^t*H (X b)

theorem modelAll (t : ℕ) : ∀ p ∈ sys t, aeval point p=0 := by
  induction t with
  | zero => exact model
  | succ t ih =>
    intro p hp
    obtain ⟨q,h,rfl⟩ := hp
    rw [map_mul,ih q h,mul_zero]

theorem normalPoint (t n : ℕ) : Normal (sys t) n (aeval point).toLinearMap := by
  refine ⟨?_,map_one (aeval point)⟩
  intro p h
  change aeval point p=0
  induction h with
  | ax hp _ => exact modelAll _ _ hp
  | zero => exact map_zero _
  | add _ _ e f => rw [map_add,e,f,add_zero]
  | smul _ _ e => rw [map_smul,e,smul_zero]
  | mulX _ _ _ h => rw [map_mul,h,mul_zero]

theorem exactRaised (t : ℕ) :
    (∀ p ∈ sys t, p.totalDegree ≤ 3+t) ∧ (target t).totalDegree ≤ 2+t ∧
    Dv (sys t) (7+t) (target t) ∧ ¬Dv (sys t) (6+t) (target t) := by
  refine ⟨shiftDegree e _ baseDeg _,?_,(raiseIff ..).mpr localUpper,fun h => localLower ((raiseIff ..).mp h)⟩
  exact (totalDegree_mul ..).trans (by
    rw [totalDegree_X_pow]
    have := hh (show Low (X b : P I) by unfold Low; simp)
    omega)

theorem gap (t : ℕ) : Obstruct (sys t) (6+t) (7+t) := by
  obtain ⟨_,l,v,w⟩ := exactRaised t
  exact (obstructIff ..).mpr ⟨normalIff.mp ⟨_,normalPoint _ _⟩,_,l.trans (by omega),v,w⟩

theorem everyOrder (n : ℕ) (hn : 6 ≤ n) :
    ∃ A : Set (P I), (∀ p ∈ A, p.totalDegree ≤ n-3) ∧
      (∀ p ∈ A, aeval point p=0) ∧
      (∃ L, Normal A n L ∧ Extends A n (n+1) L) ∧ Obstruct A n (n+1) := by
  let t := n-6
  refine ⟨sys t,fun p h => ((exactRaised t).1 _ h).trans (by omega),modelAll t,
    ⟨_,normalPoint t n,_,(normalPoint t (n+1)).1,fun _ _ => rfl⟩,?_⟩
  have q := gap t
  rwa [show 6+t=n by omega,show 7+t=n+1 by omega] at q
end Sect210.Grid
end
