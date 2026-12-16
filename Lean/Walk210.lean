import Column209
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column
noncomputable section
namespace Sect210
variable {V : Type}
set_option maxHeartbeats 1500000
lemma vanish {A : Set (P V)} {d : ℕ} {k : ℕ} (odd : k%2=1) (s : ℕ → P V)
    (wrap : ∀ i, s (i+k) = s i) (step : ∀ i, PC3Derivable A d (s i+s (i+1))) :
    ∀ i, PC3Derivable A d (s i) := by
  intro i
  have walk (n : ℕ) : PC3Derivable A d (if n%2=0 then s i-s (i+n) else s i+s (i+n)) := by
    induction n with
    | zero => simpa using (PC3Derivable.zero (F:=A) (B:=d))
    | succ n ih =>
      rw [← Nat.add_assoc]
      by_cases t : n%2=0
      · rw [ite_eq_right (by omega)]
        rw [ite_eq_left t] at ih
        rw [show s i + s (i+n+1) = (s i-s (i+n))+(s (i+n)+s (i+n+1)) by ring]
        exact ih.add (step (i+n))
      · rw [ite_eq_left (by omega)]
        rw [ite_eq_right t] at ih
        rw [show s i - s (i+n+1) = (s i+s (i+n))-(s (i+n)+s (i+n+1)) by ring]
        exact minus ih (step (i+n))
  have u := walk k
  rw [ite_eq_right (by omega), wrap] at u
  have w := u.add u
  rw [show s i+s i+(s i+s i) = s i by linear_combination s i * (three (V:=V))] at w
  exact w


abbrev Dv (A : Set (P V)) (d : ℕ) := PC3Derivable A d
variable {A : Set (P V)} {d : ℕ} {p q : P V}

lemma dn (h : Dv A d p) : Dv A d (-p) := by
  simpa only [zero_sub] using minus (PC3Derivable.zero (F:=A) (B:=d)) h

lemma up {d' : ℕ} (h : Dv A d p) (le : d ≤ d') : Dv A d' p := by
  induction h with
  | ax e t => exact .ax e (t.trans le)
  | zero => exact .zero
  | add _ _ h g => exact h.add g
  | smul c _ h => exact h.smul c
  | mulX i _ h ih => exact ih.mulX i (h.trans le)

lemma flipH (e : Dv A d (H (p-q))) : Dv A d (H (q-p)) := by
  rwa [show H (q-p)=H (p-q) by unfold H;ring]

/-- A sequence of centred columns. The upper index n is the last level. -/
structure Walk (A : Set (P V)) (d k n : ℕ) (f : ℕ → ℕ → P V) : Prop where
  low : ∀ t i, Low (f t i)
  field : ∀ t i, Dv A d (F (f t i))
  wrap : ∀ t i, f t (i+k)=f t i
  right : ∀ t, t ≤ n → ∀ i, Dv A d (H (f t i - f (t-1) (i+1)))
  left : ∀ t, t ≤ n → ∀ i, Dv A d (H (f t (i+1) - f (t-1) i))

theorem build (k n d : ℕ) (hk : 3 ≤ k) (hd : 3 ≤ d) :
    let A := color3System (genMycielski k (n+1))
    ∃ f, Walk A d k n f ∧ ∀ i, Dv A d (H (f n i)) := by
  dsimp only
  let G := genMycielski k (n+1)
  let o : Fin ((n+1)*k+1) := ⟨(n+1)*k,by omega⟩
  have pos : 0<k := by omega
  have bound (t i : ℕ) : min t n*k+i%k < (n+1)*k := by
    have a := Nat.mul_le_mul_right k (show min t n+1 ≤ n+1 by omega)
    rw [Nat.add_mul,one_mul] at a
    have := Nat.mod_lt i pos;omega
  let v (t i : ℕ) : Fin ((n+1)*k+1) := ⟨min t n*k+i%k, Nat.lt_succ_of_lt (bound t i)⟩
  have div (t i) (lt : t ≤ n) : (v t i).val/k = t := by
    dsimp [v];rw [min_eq_left lt,Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt (Nat.mod_lt i pos),zero_add]
  have rem (t i) : (v t i).val%k = i%k := by simp [v]
  have cyc (i) : cycleAdj k (i%k) ((i+1)%k) := Or.inl (Nat.mod_add_mod ..)
  have next (i) : i%k ≠ (i+1)%k := by
    intro h
    have := Nat.mod_lt i pos
    have a : (i%k+1)%k=i%k := (Nat.mod_add_mod ..).trans h.symm
    by_cases q : i%k+1<k
    · rw [Nat.mod_eq_of_lt q] at a;omega
    · rw [show i%k+1=k by omega,Nat.mod_self] at a;omega
  have adj (t i j) (ht : t ≤ n) (ne : i%k ≠ j%k) (a : cycleAdj k (i%k) (j%k)) :
      G.Adj (v t i) (v (t-1) j) := by
    refine ⟨fun h => ne ((rem t i).symm.trans ((congrArg (fun m => m.val%k) h).trans (rem _ j))),?_⟩
    by_cases e : t=0
    · subst t
      refine Or.inl ?_
      simpa [v] using And.intro (Nat.mod_lt i pos) (And.intro (Nat.mod_lt j pos) a)
    · exact Or.inr (Or.inl ⟨bound _ _,bound _ _,by rw [div t i ht,div (t-1) j (by omega)];omega,
        by rw [rem,rem];exact a⟩)
  refine ⟨fun t i => X (v t i)-X o,⟨fun t i => subdeg ..,fun t i => diffD G _ _ hd,?_,?_,?_⟩,?_⟩
  · intro t i; simp [v]
  · intro t h i;rw [sub_sub_sub_cancel_right];exact edgeD G (adj t i (i+1) h (next i) (cyc i)) (by omega)
  · intro t h i;rw [sub_sub_sub_cancel_right];exact edgeD G (adj t (i+1) i h (next i).symm (Or.symm (cyc i))) (by omega)
  · intro i
    have b : (v n i).val < (n+1)*k := bound n i
    exact edgeD G (u:=v n i) (v:=o) ⟨fun h => (ne_of_lt b) (congrArg Fin.val h),
      Or.inr (Or.inr (Or.inr ⟨rfl,b,by rw [div _ _ le_rfl]⟩))⟩ (by omega)
end Sect210
end
