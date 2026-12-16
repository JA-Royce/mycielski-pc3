import Cancel210
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column
noncomputable section
namespace Sect210.Grid
open I
set_option maxHeartbeats 2200000

structure Period (m : M) : Prop where
  field : ∀ i s, m (i ::ₘ i ::ₘ i ::ₘ s) = m (i ::ₘ s)
  top : ∀ s, m (e ::ₘ e ::ₘ s) = m s

lemma seedPeriod : Period seed := by
  have par (n : ℕ) : (n+1+1)%2=n%2 := by omega
  constructor
  · intro i s;cases i <;> simp [seed,par]
  · intro s;simp [seed,par]

lemma pass {m : M} (p : Period m) (i : I) : Period (step m i) := by
  constructor
  · intro x s; unfold step
    rw [Multiset.cons_swap i x,Multiset.cons_swap i x,Multiset.cons_swap i x];exact p.field _ _
  · intro s; unfold step
    rw [Multiset.cons_swap i e,Multiset.cons_swap i e];exact p.top _

def red (n : ℕ) := if n = 0 then 0 else 2 - n%2
lemma redPeriod (n : ℕ) : red (n+1+1+1) = red (n+1) := by simp [red];omega
lemma redLe (n : ℕ) : red n ≤ n := by unfold red;split <;> omega
lemma redLt (n : ℕ) (h : 3 ≤ n) : red n < n := by unfold red;split <;> omega
lemma redId (n : ℕ) (h : n<3) : red n = n := by unfold red;split <;> omega

def changeSix (m : M) (s : MS) : K :=
  if red (s.count a) + red (s.count b) + red (s.count c) + red (s.count d) + s.count e % 2 = 6 then
    row m (red (s.count a) + 3*red (s.count b) + 9*red (s.count c) + 27*red (s.count d) + 81*(s.count e % 2))
  else 0

lemma changePeriod (m : M) : Period (changeSix m) := by
  have par (n : ℕ) : (n+1+1)%2=n%2 := by omega
  constructor
  · intro i s;cases i <;> simp [changeSix,redPeriod,par]
  · intro s;simp [changeSix,par]

lemma cardAll (s : MS) : s.count a+s.count b+s.count c+s.count d+s.count e = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih => cases i <;> simp <;> omega

lemma finiteChange (m : M) (s : MS) (h : s.card ≤ 6) : changeSix m s = delta m s := by
  have v := cardAll s
  have a1 := redLe (s.count a)
  have a2 := redLe (s.count b)
  have a3 := redLe (s.count c)
  have a4 := redLe (s.count d)
  have a5 := Nat.mod_le (s.count e) 2
  unfold changeSix delta
  split
  · have ha : s.count a <3 := by by_contra q; have := redLt (s.count a) (by omega);omega
    have hb : s.count b <3 := by by_contra q; have := redLt (s.count b) (by omega);omega
    have hc : s.count c <3 := by by_contra q; have := redLt (s.count c) (by omega);omega
    have hd : s.count d <3 := by by_contra q; have := redLt (s.count d) (by omega);omega
    have he : s.count e <2 := by omega
    rw [ite_eq_left ⟨by omega,ha,hb,hc,hd,he⟩,redId _ ha,redId _ hb,redId _ hc,redId _ hd,Nat.mod_eq_of_lt he]
  · symm;apply ite_eq_right
    rintro ⟨eq,ha,hb,hc,hd,he⟩
    have := redId _ ha;have := redId _ hb;have := redId _ hc;have := redId _ hd
    omega

def fix (m : M) : M := fun s => m s + changeSix m s

lemma fixLow (m : M) (s : MS) (h : s.card ≤ 5) : fix m s = m s := by
  unfold fix;rw [finiteChange m s (by omega),small _ _ h,add_zero]

lemma fixPeriod {m : M} (u : Period m) : Period (fix m) := by
  constructor
  · intro i s;unfold fix; rw [u.field,(changePeriod m).field]
  · intro s;unfold fix; rw [u.top,(changePeriod m).top]

lemma fixOk {m : M} (p : Period m) (h : Ok m 2) : Ok (fix m) 3 := by
  refine ⟨fun i s _ => (fixPeriod p).field i s, fun s _ => (fixPeriod p).top s,?_⟩
  intro s hs
  by_cases l : s.card ≤ 2
  · have g (x y z : I) := fixLow m (x ::ₘ y ::ₘ z ::ₘ s) (by simp;omega)
    have a (x : I) := fixLow m (x ::ₘ s) (by simp;omega)
    unfold j;simp only [g,a];exact h.cubic s l
  · have g (x y z : I) := finiteChange m (x ::ₘ y ::ₘ z ::ₘ s) (by simp;omega)
    have a (x : I) := finiteChange m (x ::ₘ s) (by simp;omega)
    have e : j (fix m) s = j m s + j (delta m) s := by
      unfold j fix;simp only [g,a];ring
    rw [e,cancel h (fun i t _ => p.field i t) (fun t _ => p.top t) s (by omega),add_neg_cancel]

def tests : Set (Test I) := {l | ∃ m : M, Period m ∧ Ok m 3 ∧ l = value m}

theorem stableTests : Stable localSystem 6 tests := by
  constructor
  · rintro _ ⟨m,_,h,rfl⟩ q hq _
    exact killsInput h q hq
  · rintro _ ⟨m,p,h,rfl⟩ i
    exact ⟨_,⟨fix (step m i),fixPeriod (pass p i),fixOk (pass p i) (lower h i),rfl⟩,
      fun q hq => (agree (fixLow (step m i)) q hq).trans (valueX m i q).symm⟩

def witness := value (fix seed)
theorem witnessKills : Kills localSystem 6 witness :=
  fun _ hp => stable_sound stableTests hp _ ⟨fix seed,fixPeriod seedPeriod,fixOk seedPeriod seedOk,rfl⟩
theorem normWitness : witness 1 = 1 := by
  unfold witness;rw [valueOne,fixLow _ _ (by simp)];decide
theorem detects : witness (H (X b)) ≠ 0 := by
  unfold witness;rw [valueH,fixLow _ _ (by simp),fixLow _ _ (by simp)];decide

theorem localLower : ¬PC3Derivable localSystem 6 (H (X b)) := fun h => detects (witnessKills _ h)
theorem exactLocal : PC3Derivable localSystem 7 (H (X b)) ∧
    ¬PC3Derivable localSystem 6 (H (X b)) := ⟨localUpper,localLower⟩

end Sect210.Grid
end
