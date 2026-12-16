import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Field.ZMod
-- source PEqualNP.Defs.ProofComplexityPC3
section

/-!
# Definitions of the proof complexity program: polynomial calculus over the three-element field

* `PC3Derivable F B p`: the polynomial `p` has a polynomial calculus derivation from the set
  `F` of polynomials over `ZMod 3` in which every line has unreduced total degree at most `B`.
* `PC3Refutable F B`: the constant `1` is derivable from `F` in degree `B`.
* `color3System G`: the one-variable-per-vertex three-colouring polynomial system of a simple
  graph `G` over `ZMod 3`, with field axioms `X v ^ 3 - X v` and edge axioms
  `(X u - X v) ^ 2 - 1`.
* `genMycielski k r`: the generalized Mycielskian `GM(k, r) = M_{r-1}(C_k)` of the `k`-cycle
  with `r` levels counting the base cycle (i.e. `r - 1` shadow levels) and an apex, on
  `r * k + 1` vertices.

A polynomial `p` stands for the equation `p = 0`.
-/

namespace PEqualNP.ProofComplexity

open MvPolynomial

/-- Polynomial calculus over the field with three elements, with a bound `B` on the total
degree of every unreduced line. The lines are polynomials over `ZMod 3` in the variables `σ`,
and a line `p` stands for the equation `p = 0`. The rules:

* `ax`: a polynomial of `F` of total degree at most `B`;
* `zero`: the zero polynomial;
* `add`: the sum of two derived lines;
* `smul`: a scalar multiple of a derived line over `ZMod 3`;
* `mulX`: the product `X j * p` of a variable and a derived line, when the unreduced product
  `X j * p` has `totalDegree ≤ B` (strict degree rule, before any reduction modulo
  `X v ^ 3 - X v`).

Over `ZMod 3`, `smul` is redundant with `zero` and `add` (since `2 • p = p + p`), and is
included so that the derivable lines visibly form a `ZMod 3`-linear subspace. -/
inductive PC3Derivable {σ : Type} (F : Set (MvPolynomial σ (ZMod 3))) (B : ℕ) :
    MvPolynomial σ (ZMod 3) → Prop
  | ax {p : MvPolynomial σ (ZMod 3)} (hp : p ∈ F) (hdeg : p.totalDegree ≤ B) :
      PC3Derivable F B p
  | zero : PC3Derivable F B 0
  | add {p q : MvPolynomial σ (ZMod 3)} (hp : PC3Derivable F B p) (hq : PC3Derivable F B q) :
      PC3Derivable F B (p + q)
  | smul (c : ZMod 3) {p : MvPolynomial σ (ZMod 3)} (hp : PC3Derivable F B p) :
      PC3Derivable F B (c • p)
  | mulX (j : σ) {p : MvPolynomial σ (ZMod 3)} (hp : PC3Derivable F B p)
      (hdeg : (X j * p).totalDegree ≤ B) : PC3Derivable F B (X j * p)

/-- A polynomial calculus refutation of `F` over `ZMod 3` in degree `B`: a derivation of the
constant `1`, that is, of the contradictory equation `1 = 0`. -/
def PC3Refutable {σ : Type} (F : Set (MvPolynomial σ (ZMod 3))) (B : ℕ) : Prop :=
  PC3Derivable F B 1

/-- The one-variable-per-vertex three-colouring polynomial system of a simple graph `G` over
`ZMod 3`. Each vertex `v` has a single variable `X v` taking values in `ZMod 3`. The system has:

* the field axiom `X v ^ 3 - X v` for every vertex `v`;
* the edge axiom `(X u - X v) ^ 2 - 1` for every edge `G.Adj u v`.

Over `ZMod 3`, `(X u - X v) ^ 2 - 1 = X u ^ 2 + X u * X v + X v ^ 2 - 1`, and for
`a b : ZMod 3`, `(a - b) ^ 2 - 1 = 0` holds if and only if `a ≠ b`. Thus the common zeros
of `color3System G` in `V → ZMod 3` are exactly the proper three-colourings of `G`.

Note: this is the one-variable-per-vertex `ZMod 3` encoding, not the Boolean one-hot
per-vertex-colour encoding (`3` Boolean variables per vertex), so literature degree bounds
for the Boolean encoding do not transfer automatically. -/
def color3System {V : Type} (G : SimpleGraph V) : Set (MvPolynomial V (ZMod 3)) :=
  {p | (∃ v : V, p = X v ^ 3 - X v) ∨
    ∃ u v : V, G.Adj u v ∧ p = (X u - X v) ^ 2 - 1}

/-- Adjacency on a `k`-cycle (for `k ≥ 3` and residues `< k`): `i` and `j` differ by `1`
modulo `k`. -/
def cycleAdj (k i j : ℕ) : Prop :=
  (i + 1) % k = j ∨ (j + 1) % k = i

/-- Adjacency relation of the generalized Mycielskian `GM(k, r) = M_{r-1}(C_k)` on `r * k + 1`
vertices (`r` levels counting the base cycle, i.e. `r - 1` shadow levels, plus an apex):
* vertices `0 .. k - 1` form level `0`, a `k`-cycle;
* for `0 ≤ l < r - 1`, vertex `(l + 1) * k + i` on level `l + 1` is joined to the two
  cycle-neighbours of `i` on level `l`;
* vertex `r * k` is the apex, joined to every vertex on the top level `r - 1`. -/
def genMycielskiAdj (k r : ℕ) (u v : Fin (r * k + 1)) : Prop :=
  u ≠ v ∧
  ((u.val < k ∧ v.val < k ∧ cycleAdj k u.val v.val) ∨
   (u.val < r * k ∧ v.val < r * k ∧
     (u.val / k + 1 = v.val / k ∨ v.val / k + 1 = u.val / k) ∧
     cycleAdj k (u.val % k) (v.val % k)) ∨
   (u.val = r * k ∧ v.val < r * k ∧ v.val / k + 1 = r) ∨
   (v.val = r * k ∧ u.val < r * k ∧ u.val / k + 1 = r))

/-- The generalized Mycielskian `GM(k, r) = M_{r-1}(C_k)` of the `k`-cycle with `r` levels
counting the base cycle (`r - 1` shadow levels) and an apex. `genMycielski 5 2 = M_1(C_5)` is
the 11-vertex Grötzsch graph (20 edges); `genMycielski 7 3 = M_2(C_7)` is the 22-vertex graph
`GM(7, 3)` (42 edges). -/
def genMycielski (k r : ℕ) : SimpleGraph (Fin (r * k + 1)) where
  Adj := genMycielskiAdj k r
  symm := ⟨by
    intro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | h3 | h4
    · exact Or.inl ⟨h2, h1, Or.symm h3⟩
    · exact Or.inr (Or.inl ⟨h2, h1, Or.symm h3, Or.symm h4⟩)
    · exact Or.inr (Or.inr (Or.inr h3))
    · exact Or.inr (Or.inr (Or.inl h4))⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (k r : ℕ) : DecidableRel (genMycielski k r).Adj := fun u v => by
  dsimp [genMycielski, genMycielskiAdj, cycleAdj]
  infer_instance

end PEqualNP.ProofComplexity
end

-- source PC208
section
/-
Section 208 • strict polynomial calculus over ZMod 3.
The definitions below are imported unchanged from open-goat/pequalnp-proofs.
Reference revision 4db4bf951404b36631eab8311508cfb712268273.
-/

/-!
Degree-four polynomial calculus for the one-shadow Mycielski construction.
The apex is kept as an indeterminate throughout. No field reduction takes
place inside a multiplication step.
-/
open MvPolynomial
open PEqualNP.ProofComplexity
noncomputable section
namespace Section208

variable {V : Type}
private abbrev P (V : Type) := MvPolynomial V (ZMod 3)
private abbrev D (G : SimpleGraph V) := PC3Derivable (color3System G) 4
private def d (i a : V) : P V := X i - X a
private def F (x : P V) := x ^ 3 - x
private def H (x : P V) := x ^ 2 - 1
private def S (x p : P V) := x + (1 - x^2) * p
private def R (x q : P V) := x^2 + x*q

private lemma charThree : (3 : P V) = 0 := by
  simpa only [map_ofNat, map_zero] using congrArg (C : ZMod 3 →+* P V) (show (3 : ZMod 3) = 0 by decide)

variable {G : SimpleGraph V} {f g : P V}

private lemma subD (hf : D G f) (hg : D G g) : D G (f-g) := by
  simpa [sub_eq_add_neg] using hf.add (hg.smul (-1))

private lemma degD (i a : V) : (d i a).totalDegree ≤ 1 := by
  exact (totalDegree_sub ..).trans (by simp)

private lemma degH (h : f.totalDegree ≤ 1) : (H f).totalDegree ≤ 2 :=
  (totalDegree_sub ..).trans (max_le ((totalDegree_pow ..).trans (by omega)) (by simp))

private lemma degF (h : f.totalDegree ≤ 1) : (F f).totalDegree ≤ 3 :=
  (totalDegree_sub ..).trans (max_le ((totalDegree_pow ..).trans (by omega)) (by omega))

private lemma degR (hf : f.totalDegree ≤ 1) (hg : g.totalDegree ≤ 1) :
    (R f g).totalDegree ≤ 2 :=
  (totalDegree_add ..).trans (max_le ((totalDegree_pow ..).trans (by omega))
    ((totalDegree_mul ..).trans (by omega)))

private lemma degS (hf : f.totalDegree ≤ 1) (hg : g.totalDegree ≤ 1) :
    (S f g).totalDegree ≤ 3 := by
  have h1 : (1 - f^2).totalDegree ≤ 2 :=
    (totalDegree_sub ..).trans (max_le (by simp) ((totalDegree_pow ..).trans (by omega)))
  exact (totalDegree_add ..).trans (max_le (by omega) ((totalDegree_mul ..).trans (by omega)))

/-- Each centered multiplication consists of two legal variable multiplications. -/
private lemma mult (i a : V) (hf : D G f) (bound : f.totalDegree ≤ 3) :
    D G (d i a * f) := by
  have ok (j : V) : ((X j : P V)*f).totalDegree ≤ 4 :=
    (totalDegree_mul ..).trans (by rw [totalDegree_X]; omega)
  rw [d, sub_mul]
  exact subD (hf.mulX i (ok i)) (hf.mulX a (ok a))

private lemma edge {u v : V} (huv : G.Adj u v) : D G (H (d u v)) :=
  .ax (Or.inr ⟨u,v,huv,rfl⟩) ((degH (degD ..)).trans (by decide))

private lemma fieldD (G : SimpleGraph V) (i a : V) : D G (F (d i a)) := by
  have base (j : V) : D G (F (X j)) :=
    .ax (Or.inl ⟨j,rfl⟩) ((degF (by simp)).trans (by decide))
  have he : F (d i a) = F (X i : P V) - F (X a) := by
    unfold F d
    linear_combination (-X i * X a * (X i - X a)) * (charThree (V:=V))
  rw [he]
  exact subD (base i) (base a)

private lemma cross {i b a : V} (hib : G.Adj i b) (hba : G.Adj b a) :
    D G (R (d i a) (d b a)) := by
  have he : R (d i a) (d b a) = H (d i b) - H (d b a) := by
    unfold R H d
    linear_combination ((X i-X a) * (X b-X a)) * (charThree (V:=V))
  rw [he]
  exact subD (edge hib) (edge hba)

/-- Local identity for the two selectors. This is a polynomial identity in characteristic three. -/
private lemma selectorIdentity (x y p q : P V) :
    S x p + S y q =
      (x*H (x-y) + y*H (x-y) - p*H (x-y) - q*H (x-y)) +
      (q*R x q + y*R x q) + (p*R y p + x*R y p)
      - x*H q - y*H p - F x - F y := by
  unfold S R H F
  linear_combination (-x*y*(p+q)) * (charThree (V:=V))

private lemma opposite {i j b c a : V} (ij : G.Adj i j)
    (ic : G.Adj i c) (jb : G.Adj j b) (ba : G.Adj b a) (ca : G.Adj c a) :
    D G (S (d i a) (d b a) + S (d j a) (d c a)) := by
  have diff : d i a - d j a = d i j := by unfold d; ring
  have e := edge ij
  have r := cross ic ca
  have s := cross jb ba
  have e' := (degH (degD i j)).trans (show 2 ≤ 3 by decide)
  have r' := (degR (degD i a) (degD c a)).trans (show 2 ≤ 3 by decide)
  have s' := (degR (degD j a) (degD b a)).trans (show 2 ≤ 3 by decide)
  rw [selectorIdentity, diff]
  have he := subD (subD ((mult i a e e').add (mult j a e e')) (mult b a e e')) (mult c a e e')
  have hr := (mult c a r r').add (mult j a r r')
  have hs := (mult b a s s').add (mult i a s s')
  have hq := mult i a (edge ca) ((degH (degD ..)).trans (by decide))
  have hp := mult j a (edge ba) ((degH (degD ..)).trans (by decide))
  exact subD (subD (subD (subD ((he.add hr).add hs) hq) hp) (fieldD G i a)) (fieldD G j a)

/-- Only the first two products in this argument may need degree four. -/
private lemma finish {i b a : V} (ba : G.Adj b a)
    (h : D G (S (d i a) (d b a))) : PC3Refutable (color3System G) 4 := by
  let x := d i a
  let p := d b a
  have hx := degD i a
  have hp := degD b a
  have xx : D G (x^2) := by
    rw [show x^2 = x*S x p + p*F x by unfold S F; ring]
    exact (mult i a h (degS hx hp)).add (mult b a (fieldD G i a) (degF hx))
  have sq : (x^2).totalDegree ≤ 3 := (totalDegree_pow ..).trans (by change 2*(d i a).totalDegree ≤ 3; omega)
  have sum : D G (x+p) := by
    rw [show x+p = S x p + p*x^2 by unfold S; ring]
    exact h.add (mult b a xx sq)
  have ds : (x+p).totalDegree ≤ 3 :=
    (totalDegree_add ..).trans (max_le (hx.trans (by decide)) (hp.trans (by decide)))
  have eq : (1 : P V) = x^2 + p*(x+p) - x*(x+p) - H p := by unfold H; ring
  change D G 1
  rw [eq]
  exact subD (subD (xx.add (mult b a sum ds)) (mult i a sum ds)) (edge ba)

/-- An odd closed walk with a common apex and a shadow for each occurrence
    suffices. The walk may revisit vertices. -/
theorem oddLift {k : ℕ} (odd : k % 2 = 1) (a : V) (u b : ℕ → V)
    (hu : u k = u 0) (hb : b k = b 0)
    (spoke : ∀ i, G.Adj (b i) a)
    (base : ∀ i, G.Adj (u i) (u (i+1)))
    (left : ∀ i, G.Adj (u i) (b (i+1)))
    (right : ∀ i, G.Adj (u (i+1)) (b i)) :
    PC3Refutable (color3System G) 4 := by
  let s := fun j => S (d (u j) a) (d (b j) a)
  have step (i : ℕ) : D G (s i + s (i+1)) :=
    opposite (base i) (left i) (right i) (spoke i) (spoke (i+1))
  have walk (i : ℕ) : D G (if i%2=0 then s 0 - s i else s 0 + s i) := by
    induction i with
    | zero => simpa using (PC3Derivable.zero (F:=color3System G) (B:=4))
    | succ i ih =>
      by_cases even : i%2 = 0
      · rw [ite_eq_right (by omega)]
        rw [ite_eq_left even] at ih
        rw [show s 0 + s (i+1) = (s 0 - s i) + (s i + s (i+1)) by ring]
        exact ih.add (step i)
      · rw [ite_eq_left (by omega)]
        rw [ite_eq_right even] at ih
        rw [show s 0 - s (i+1) = (s 0 + s i) - (s i + s (i+1)) by ring]
        exact subD ih (step i)
  have h := walk k
  have wrap : s k = s 0 := by unfold s; rw [hu, hb]
  rw [ite_eq_right (by omega),wrap] at h
  have he : (s 0 + s 0) + (s 0 + s 0) = s 0 := by
    linear_combination s 0 * (charThree (V:=V))
  have result := h.add h
  rw [he] at result
  exact finish (spoke 0) result

end Section208

/-- The statement of OpenGoat L-pcx-763, with no added hypotheses. -/
theorem PEqualNP.Outside.L_pcx_763 :
    ∀ k : ℕ, 3 ≤ k → k % 2 = 1 →
      PEqualNP.ProofComplexity.PC3Refutable
        (PEqualNP.ProofComplexity.color3System
          (PEqualNP.ProofComplexity.genMycielski k 2)) 4 := by
  intro k hk odd
  have pos : 0 < k := by omega
  let a : Fin (2*k+1) := ⟨2*k,by omega⟩
  let u : ℕ → Fin (2*k+1) := fun i => ⟨i%k, by have := Nat.mod_lt i pos; omega⟩
  let b : ℕ → Fin (2*k+1) := fun i => ⟨k + i%k, by have := Nat.mod_lt i pos; omega⟩
  have hu : u k = u 0 := by apply Fin.ext; simp [u]
  have hb : b k = b 0 := by apply Fin.ext; simp [b]
  have bounds (i : ℕ) : (u i).val < k := Nat.mod_lt i pos
  have bounds' (i : ℕ) : k ≤ (b i).val ∧ (b i).val < 2*k := by
    dsimp [b]; have := Nat.mod_lt i pos; omega
  have divU (i : ℕ) : (u i).val / k = 0 := Nat.div_eq_of_lt (bounds i)
  have divB (i : ℕ) : (b i).val / k = 1 := by
    dsimp [b]; rw [Nat.add_div_left _ pos, Nat.div_eq_of_lt (Nat.mod_lt i pos)]
  have modU (i : ℕ) : (u i).val % k = i%k := Nat.mod_mod _ _
  have modB (i : ℕ) : (b i).val % k = i%k := by simp [b]
  have cyc (i : ℕ) : cycleAdj k (i%k) ((i+1)%k) := Or.inl (Nat.mod_add_mod ..)
  have neq (i : ℕ) : u i ≠ u (i+1) := by
    intro he
    have eq : i % k = (i+1) % k := congrArg Fin.val he
    have hi := Nat.mod_lt i pos
    have aux : (i%k + 1) % k = i % k := (Nat.mod_add_mod ..).trans eq.symm
    by_cases ht : i%k + 1 < k
    · rw [Nat.mod_eq_of_lt ht] at aux; omega
    · rw [show i%k+1=k by omega, Nat.mod_self] at aux; omega
  have cross (i j : ℕ) (h : cycleAdj k (i%k) (j%k)) :
      (genMycielski k 2).Adj (u i) (b j) := by
    have h1 := bounds i
    obtain ⟨h2,h3⟩ := bounds' j
    refine ⟨by intro he; rw [he] at h1; omega, Or.inr (Or.inl ⟨by omega,h3,Or.inl ?_,?_⟩)⟩
    · rw [divU,divB]
    · rw [modU,modB]; exact h
  apply Section208.oddLift odd a u b hu hb
  · intro i
    have ha : a.val = 2*k := rfl
    have h := (bounds' i).2
    exact ⟨by intro he; rw [he, ha] at h; omega,
      Or.inr (Or.inr (Or.inr ⟨ha,h,by rw [divB]⟩))⟩
  · intro i
    exact ⟨neq i, Or.inl ⟨bounds i,bounds (i+1),cyc i⟩⟩
  · intro i; exact cross i (i+1) (cyc i)
  · intro i; exact cross (i+1) i (Or.symm (cyc i))
end


/-! A degree-three linear functional for triangle-free graphs.
The functional need not be an expectation with respect to a probability measure. -/
noncomputable section
namespace Moment208
open MvPolynomial
open scoped Classical
abbrev K := ZMod 3
abbrev P (V : Type) := MvPolynomial V K
variable {V : Type} (G : SimpleGraph V) (w : V → K)

def repeated (a b : V) : K :=
  if a=b then w a else if G.Adj a b then w b - w a else 0

def pick (a b c : V) : K :=
  if (G.Adj a b ∧ G.Adj a c) ∨ (¬ G.Adj a b ∧ ¬ G.Adj a c ∧ G.Adj b c)
    then w a else 0

def tri (a b c : V) : K :=
  if a=b then repeated G w a c
  else if a=c then repeated G w a b
  else if b=c then repeated G w b a
  else pick G w a b c + pick G w b c a + pick G w c a b

lemma pswap (a b c : V) : pick G w a b c = pick G w a c b := by
  have e : G.Adj b c ↔ G.Adj c b := ⟨fun h => h.symm, fun h => h.symm⟩
  by_cases h : G.Adj a b <;> by_cases g : G.Adj a c <;> simp [pick,e,h,g]

lemma tri12 (a b c : V) : tri G w a b c = tri G w b a c := by
  by_cases e : a=b
  · subst b; rfl
  by_cases f : a=c
  · subst c; simp [tri,e,Ne.symm e]
  by_cases g : b=c
  · subst c; simp [tri,e,Ne.symm e]
  simp only [tri, ite_eq_right e, ite_eq_right (Ne.symm e), ite_eq_right f, ite_eq_right g]
  rw [pswap G w a b c, pswap G w b c a, pswap G w c a b]
  ac_rfl

lemma tri23 (a b c : V) : tri G w a b c = tri G w a c b := by
  by_cases e : a=b
  · subst b; simp [tri]; rintro rfl; rfl
  by_cases f : a=c
  · subst c; simp [tri,e]
  by_cases g : b=c
  · subst c; rfl
  simp only [tri, ite_eq_right e, ite_eq_right f, ite_eq_right g, ite_eq_right (Ne.symm g)]
  rw [pswap G w a b c, pswap G w b c a, pswap G w c a b]
  ac_rfl

def score : List V → K
  | [i] => w i
  | [i,j,k] => tri G w i j k
  | _ => 0

lemma scorePerm {l l' : List V} (p : l.Perm l') :
    ∀ z : List V, score G w (z++l) = score G w (z++l') := by
  induction p with
  | nil => intro; rfl
  | cons i _ ih => intro z; simpa using ih (z++[i])
  | trans _ _ ih jh => intro z; exact (ih z).trans (jh z)
  | swap i j l =>
    intro z
    rcases z with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d,t⟩⟩⟩⟩
    · rcases l with _ | ⟨c, _ | ⟨d,t⟩⟩
      · rfl
      · exact tri12 G w j i c
      · rfl
    · rcases l with _ | ⟨c,t⟩
      · exact tri23 G w a j i
      · rfl
    · rfl
    · rfl
    · rfl

def moment : Multiset V → K :=
  Quot.lift (score G w) (fun _ _ p => scorePerm G w p [])

def T : P V →ₗ[K] K :=
  (Finsupp.linearCombination K (fun s : V →₀ ℕ => moment G w s.toMultiset)).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

lemma onMono (s : V →₀ ℕ) (c : K) :
    T G w (monomial s c) = c * moment G w s.toMultiset := by
  change Finsupp.linearCombination K (fun t : V →₀ ℕ => moment G w t.toMultiset)
    (Finsupp.single s c) = _
  rw [Finsupp.linearCombination_single]; rfl

lemma join (i : V) (s : V →₀ ℕ) (c : K) :
    X i * monomial s c = monomial (Finsupp.single i 1 + s) c := by
  rw [monomial_single_add, pow_one]

@[simp] lemma T1 (i : V) : T G w (X i) = w i := by
  rw [MvPolynomial.X, onMono, Finsupp.toMultiset_single, one_nsmul, one_mul]; rfl
@[simp] lemma T2 (i j : V) : T G w (X i * X j) = 0 := by
  change T G w (X i * monomial (Finsupp.single j 1) 1) = 0
  rw [join, onMono]
  simp only [Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul, one_mul]
  rfl
@[simp] lemma T3 (i j k : V) : T G w (X i * (X j * X k)) = tri G w i j k := by
  change T G w (X i * (X j * monomial (Finsupp.single k 1) 1)) = _
  rw [join, join, onMono]
  simp only [Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul, one_mul]
  rfl
@[simp] lemma T4 (i j k l : V) : T G w (X i * (X j * (X k * X l))) = 0 := by
  change T G w (X i * (X j * (X k * monomial (Finsupp.single l 1) 1))) = _
  rw [join, join, join, onMono]
  simp only [Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul, one_mul]
  rfl
end Moment208
end


open MvPolynomial
open PEqualNP.ProofComplexity
noncomputable section
namespace Moment208
open scoped Classical
variable {V : Type} (G : SimpleGraph V) (w : V → K)

def TF : Prop := ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c

/-- The only compatibility equation for cubic moments. -/
lemma localIdentity (ht : TF G) {i j : V} (e : G.Adj i j) (a : V) :
    tri G w a i i + tri G w a i j + tri G w a j j = w a := by
  have ne := e.ne
  have en := e.symm
  by_cases ai : a=i
  · subst a; simp [tri, repeated, ne, en, e, Ne.symm ne]
  by_cases aj : a=j
  · subst a; simp [tri, repeated, ne, en, e, Ne.symm ne]
  have h1 : G.Adj i a ↔ G.Adj a i := ⟨fun h => h.symm,fun h => h.symm⟩
  have h2 : G.Adj j a ↔ G.Adj a j := ⟨fun h => h.symm,fun h => h.symm⟩
  by_cases A : G.Adj a i
  · have B := ht a i j A e
    simp [tri,repeated,pick,ai,aj,ne,Ne.symm ai,Ne.symm aj,h1,h2,A,B,e,en]
  · by_cases B : G.Adj a j <;>
      simp [tri,repeated,pick,ai,aj,ne,Ne.symm ai,Ne.symm aj,h1,h2,A,B,e,en]

lemma shiftScore (i j : V) (s : Multiset V) (h : s.card ≤ 2) :
    moment G w ({i} + ({j} + s)) = moment G (tri G w i j) s := by
  induction s using Quot.inductionOn with
  | _ l =>
    change l.length ≤ 2 at h
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c,t⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · simp at h

/-- The product degree condition is checked before reduction. It forces
    the input of every legal mulX step to be supported in degree at most 2. -/
lemma twoSteps (i j : V) (f : P V) (h : (X j * f).totalDegree ≤ 3) :
    T G w (X i * (X j * f)) = T G (tri G w i j) f := by
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [Finset.mul_sum, Finset.mul_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hs' : Finsupp.single j 1 + s ∈ (X j * f).support := by
    rw [MvPolynomial.mem_support_iff, coeff_X_mul]
    exact MvPolynomial.mem_support_iff.mp hs
  have hl : (Finsupp.single j 1 + s).toMultiset.card ≤ 3 := by
    rw [Finsupp.card_toMultiset]; exact (le_totalDegree hs').trans h
  simp only [Finsupp.toMultiset_add,Finsupp.toMultiset_single,one_nsmul,
    Multiset.card_add,Multiset.card_singleton] at hl
  rw [join,join,onMono,onMono]
  simp only [Finsupp.toMultiset_add,Finsupp.toMultiset_single,one_nsmul]
  rw [shiftScore G w i j _ (by omega)]

private lemma three : (3 : P V) = 0 := by
  simpa only [map_ofNat, map_zero] using congrArg (C : K →+* P V) (show (3 : K) = 0 by decide)

private lemma crossEq (i j : V) :
    ((X i-X j)^2 : P V) = X i*X i + X i*X j + X j*X j := by
  calc
    _ = X i*X i + X i*X j + X j*X j - 3*(X i*X j) := by ring
    _ = _ := by rw [three,zero_mul,sub_zero]

/-- The invariant keeps both the test and every once-shifted test.
    It is preserved by derivations of arbitrary length. -/
lemma invariant (ht : TF G) {f : P V} (h : PC3Derivable (color3System G) 3 f) :
    ∀ t : V → K, T G t f = 0 ∧ ∀ i, T G t (X i * f) = 0 := by
  induction h with
  | ax hp _ =>
    intro t
    rcases hp with ⟨j,rfl⟩ | ⟨i,j,e,rfl⟩
    · rw [show (X j ^ 3 : P V) = X j * (X j * X j) by ring]
      constructor
      · simp [tri, repeated]
      · intro i; simp [mul_sub]
    · rw [crossEq]
      constructor
      · rw [map_sub, map_add, map_add,T2,T2,T2]
        have ht1 : T G t 1 = 0 := by rw [MvPolynomial.one_def,onMono,Finsupp.toMultiset_zero,one_mul]; rfl
        rw [ht1]; simp
      · intro a
        rw [mul_sub, mul_add, mul_add, mul_one, map_sub,map_add,map_add,T3,T3,T3,T1,
          localIdentity G t ht e a,sub_self]
  | zero => intro t; simp
  | add _ _ h₁ h₂ =>
    intro t
    constructor
    · rw [map_add,(h₁ t).1,(h₂ t).1,add_zero]
    · intro i; rw [mul_add,map_add,(h₁ t).2,(h₂ t).2,add_zero]
  | smul c _ ih =>
    intro t
    constructor
    · rw [map_smul,(ih t).1,smul_zero]
    · intro i; rw [mul_smul_comm,map_smul,(ih t).2,smul_zero]
  | mulX j _ bound ih =>
    intro t
    refine ⟨(ih t).2 j,fun i => ?_⟩
    rw [twoSteps G t i j _ bound]
    exact (ih _).1

lemma emptyCase [IsEmpty V] {f : P V} (h : PC3Derivable (color3System G) 3 f) : f = 0 := by
  induction h with
  | ax hp _ =>
    rcases hp with ⟨j,_⟩ | ⟨i,_⟩
    · exact isEmptyElim j
    · exact isEmptyElim i
  | zero => rfl
  | add _ _ h₁ h₂ => rw [h₁,h₂,add_zero]
  | smul c _ h => rw [h,smul_zero]
  | mulX j => exact isEmptyElim j

theorem noDegreeThree (ht : TF G) : ¬PC3Refutable (color3System G) 3 := by
  intro h
  cases isEmpty_or_nonempty V with
  | inl emp => exact one_ne_zero (emptyCase G h)
  | inr non =>
    obtain ⟨i⟩ := non
    have q := (invariant G ht h (fun _ => 1)).2 i
    rw [mul_one, T1] at q
    exact one_ne_zero q
end Moment208

theorem PEqualNP.Outside.L_pcx_758 :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ a b c : Fin n, G.Adj a b → G.Adj b c → ¬ G.Adj a c) →
      ¬ PC3Refutable (color3System G) 3 :=
  fun _ G h => Moment208.noDegreeThree G h

theorem PEqualNP.Outside.L_pcx_751 :
    ¬ PC3Refutable (color3System (genMycielski 5 2)) 3 := by
  apply PEqualNP.Outside.L_pcx_758
  decide +kernel
end

open PEqualNP.ProofComplexity

theorem PEqualNP.Outside.L_pcx_752 :
    PC3Refutable (color3System (genMycielski 5 2)) 4 :=
  PEqualNP.Outside.L_pcx_763 5 (by decide) (by decide)

namespace Section208

private lemma oneStep {k i j : ℕ} (hi : i < k) (hc : (i+1)%k = j) :
    i+1=j ∨ (i+1=k ∧ j=0) := by
  by_cases h : i+1 < k
  · exact Or.inl ((Nat.mod_eq_of_lt h).symm.trans hc)
  · have e : i+1=k := by omega
    rw [e, Nat.mod_self] at hc
    exact Or.inr ⟨e,hc.symm⟩

private lemma stepCases {k i j : ℕ} (hi : i<k) (hj : j<k) (e : cycleAdj k i j) :
    i+1=j ∨ j+1=i ∨ (i+1=k ∧ j=0) ∨ (j+1=k ∧ i=0) := by
  rcases e with h|h
  · have := oneStep hi h; omega
  · have := oneStep hj h; omega

private lemma cycleTF {k i j t : ℕ} (hk : 4 ≤ k) (hi : i<k) (hj : j<k) (ht : t<k)
    (a : cycleAdj k i j) (b : cycleAdj k j t) (c : cycleAdj k i t) : False := by
  have x := stepCases hi hj a
  have y := stepCases hj ht b
  have z := stepCases hi ht c
  omega

private lemma levelOne {k v : ℕ} (hk : 0 < k) (hv : v < 2*k) :
    v/k = 1 ↔ k ≤ v := by
  by_cases h : v < k
  · rw [Nat.div_eq_of_lt h]; omega
  · have he : v = k+(v-k) := by omega
    conv_lhs => lhs; rw [he,Nat.add_div_left _ hk,Nat.div_eq_of_lt (show v-k<k by omega)]
    omega

private lemma project {k : ℕ} (hk : 0 < k) {u v : Fin (2*k+1)}
    (h : (genMycielski k 2).Adj u v) :
    (u.val=2*k ∧ k ≤ v.val ∧ v.val<2*k) ∨
    (v.val=2*k ∧ k ≤ u.val ∧ u.val<2*k) ∨
    ((u.val<k ∨ v.val<k) ∧ u.val<2*k ∧ v.val<2*k ∧
        cycleAdj k (u.val%k) (v.val%k)) := by
  rcases h.2 with ⟨hu,hv,e⟩ | ⟨hu,hv,d,e⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · refine Or.inr (Or.inr ⟨Or.inl hu,by omega,by omega,?_⟩)
    rwa [Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv]
  · have x := levelOne hk hu
    have y := levelOne hk hv
    exact Or.inr (Or.inr ⟨by omega,hu,hv,e⟩)
  · exact Or.inl ⟨a,(levelOne hk b).mp (by omega),b⟩
  · exact Or.inr (Or.inl ⟨a,(levelOne hk b).mp (by omega),b⟩)

theorem triangleFreeGM (k : ℕ) (hk : 4 ≤ k) : Moment208.TF (genMycielski k 2) := by
  intro a b c hab hbc hac
  have h : 0 < k := by omega
  have x := project h hab
  have y := project h hbc
  have z := project h hac
  have t := cycleTF hk (Nat.mod_lt a.val h) (Nat.mod_lt b.val h) (Nat.mod_lt c.val h)
  rcases x with x|x|x <;> rcases y with y|y|y <;> rcases z with z|z|z <;> try omega
  exact t x.2.2.2 y.2.2.2 z.2.2.2

theorem weaken {V : Type} {G : SimpleGraph V} {d n : ℕ}
    (h : d ≤ n) {f} (pf : PC3Derivable (color3System G) d f) :
    PC3Derivable (color3System G) n f := by
  induction pf with
  | ax hp bd => exact .ax hp (bd.trans h)
  | zero => exact .zero
  | add _ _ p q => exact .add p q
  | smul a _ p => exact .smul a p
  | mulX j _ bd p => exact .mulX j p (bd.trans h)

/-- Exact threshold for the specified PC3 system, for all odd k ≥ 5. -/
theorem exactDegree (k : ℕ) (hk : 5 ≤ k) (ho : k%2=1) (d : ℕ) :
    PC3Refutable (color3System (genMycielski k 2)) d ↔ 4 ≤ d := by
  constructor
  · intro pf
    by_contra hn
    exact Moment208.noDegreeThree _ (triangleFreeGM k (by omega))
      (weaken (show d ≤ 3 by omega) pf)
  · intro hn
    exact weaken hn (PEqualNP.Outside.L_pcx_763 k (by omega) ho)
end Section208
-- Exact types transcribed from the public JSON statements, without extra parameters.
example : ¬ PEqualNP.ProofComplexity.PC3Refutable (PEqualNP.ProofComplexity.color3System (PEqualNP.ProofComplexity.genMycielski 5 2)) 3 :=
  PEqualNP.Outside.L_pcx_751

example : PEqualNP.ProofComplexity.PC3Refutable (PEqualNP.ProofComplexity.color3System (PEqualNP.ProofComplexity.genMycielski 5 2)) 4 :=
  PEqualNP.Outside.L_pcx_752

example : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (∀ a b c : Fin n, G.Adj a b → G.Adj b c → ¬ G.Adj a c) → ¬ PEqualNP.ProofComplexity.PC3Refutable (PEqualNP.ProofComplexity.color3System G) 3 :=
  PEqualNP.Outside.L_pcx_758

example : ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → PEqualNP.ProofComplexity.PC3Refutable (PEqualNP.ProofComplexity.color3System (PEqualNP.ProofComplexity.genMycielski k 2)) 4 :=
  PEqualNP.Outside.L_pcx_763

#print axioms PEqualNP.Outside.L_pcx_751
#print axioms PEqualNP.Outside.L_pcx_752
#print axioms PEqualNP.Outside.L_pcx_758
#print axioms PEqualNP.Outside.L_pcx_763
#print axioms Section208.oddLift
#print axioms Section208.exactDegree
#check Section208.exactDegree
end

-- source Quartic208
section

/-! A quartic moment extension for graphs of odd girth at least seven.
    The convention is the strict unreduced PC3 degree of open-goat/pequalnp-proofs. -/
open MvPolynomial PEqualNP.ProofComplexity
noncomputable section
namespace Quartic208
open scoped Classical
abbrev K := ZMod 3
abbrev P (V : Type) := MvPolynomial V K
variable {V : Type} {G : SimpleGraph V}

structure Sparse (G : SimpleGraph V) : Prop where
  tri : ∀ i j k, G.Adj i j → G.Adj j k → ¬G.Adj i k
  five : ∀ i j k l m, G.Adj i j → G.Adj j k → G.Adj k l → G.Adj l m → ¬G.Adj m i

structure Data (G : SimpleGraph V) where
  c : K
  w : V → V → K
  sym : ∀ i j, w i j = w j i
  edge : ∀ i j, G.Adj i j → w i i + w i j + w j j = c

namespace Data
variable (t : Data G)

def H (i j : V) : K :=
  if i=j then t.w i i else if G.Adj i j then -t.w i j
  else if ∃ u, G.Adj i u ∧ G.Adj u j then 0 else t.w i i + t.w i j + t.w j j

lemma Hsym (i j : V) : t.H i j = t.H j i := by
  by_cases h : i=j
  · subst j; rfl
  have h' : G.Adj i j ↔ G.Adj j i := ⟨fun e => e.symm,fun e => e.symm⟩
  have ex : (∃ u, G.Adj i u ∧ G.Adj u j) ↔ (∃ u, G.Adj j u ∧ G.Adj u i) :=
    ⟨fun ⟨u,a,b⟩ => ⟨u,b.symm,a.symm⟩,fun ⟨u,a,b⟩ => ⟨u,b.symm,a.symm⟩⟩
  simp only [H,h,Ne.symm h, ite_false,h',ex,t.sym i j]
  rw [show t.w i i + t.w j i + t.w j j = t.w j j + t.w j i + t.w i i by ring]

@[simp] lemma Hii (i : V) : t.H i i = t.w i i := by simp [H]

lemma H1 {i j : V} (a : G.Adj i j) : t.H i j = -t.w i j := by simp [H,a.ne,a]

lemma H2 (g : Sparse G) {i j k : V} (a : G.Adj i j) (b : G.Adj j k) (d : i ≠ k) :
    t.H i k = 0 := by
  have q : ∃ u, G.Adj i u ∧ G.Adj u k := ⟨j,a,b⟩
  simp [H,d,g.tri _ _ _ a b,q]

lemma H3 (g : Sparse G) {i j k l : V} (a : G.Adj i j) (b : G.Adj j k) (e : G.Adj k l)
    (ne : ¬G.Adj i l) : t.H i l = t.w i i + t.w i l + t.w l l := by
  have d : i ≠ l := by rintro rfl; exact g.tri _ _ _ a b e.symm
  have z : ¬∃ u, G.Adj i u ∧ G.Adj u l := by
    rintro ⟨u,x,y⟩;exact g.five _ _ _ _ _ a b e y.symm x.symm
  simp [H,d,ne,z]

/-- Value of Xi^2 Xj Xk. -/
def D (i j k : V) : K :=
  if j=k then t.H i j else if G.Adj j k then t.w i i - t.H i j - t.H i k
  else if G.Adj i j then (if G.Adj i k then t.w i i - t.c else 0)
  else if G.Adj i k then 0 else t.w j k

lemma Dsym (i j k : V) : t.D i j k = t.D i k j := by
  by_cases h : j=k
  · subst k;rfl
  have h' : G.Adj j k ↔ G.Adj k j := ⟨fun e => e.symm,fun e => e.symm⟩
  simp only [D,h,Ne.symm h,ite_false,h',t.sym j k]
  rw [show t.w i i - t.H i j - t.H i k = t.w i i - t.H i k - t.H i j by ring]
  by_cases a : G.Adj i j <;> by_cases b : G.Adj i k <;> simp [a,b]

@[simp] lemma Dii (i j : V) : t.D i j j = t.H i j := by simp [D]
lemma De {j k : V} (i : V) (e : G.Adj j k) :
    t.D i j k = t.w i i - t.H i j - t.H i k := by simp [D,e.ne,e]
@[simp] lemma Dfirst (i k : V) : t.D i i k = t.w i k := by
  by_cases a : i=k
  · subst k; simp
  by_cases b : G.Adj i k
  · rw [t.De _ b,t.Hii,t.H1 b];ring
  simp [D,a,b]

lemma cancel (g : Sparse G) {i j : V} (a : G.Adj i j) (k : V) :
    t.D i j k + t.D j i k = 0 := by
  by_cases di : i=k
  · subst k; rw [t.Dsym,t.Dfirst,t.Dii,t.Hsym,t.H1 a];ring
  by_cases dj : j=k
  · subst k; rw [t.Dii,t.Dsym j,t.Dfirst,t.H1 a,t.sym j i];ring
  by_cases b : G.Adj i k
  · have n := g.tri _ _ _ a.symm b
    rw [t.De _ b,t.H2 g a.symm b dj,t.Hsym j i,t.H1 a]
    simp only [D,dj,n,ite_false,a,b,ite_true]
    rw [←t.edge _ _ a]; ring
  by_cases c : G.Adj j k
  · rw [t.De _ c,t.H2 g a c di,t.H1 a]
    simp only [D,di,b,ite_false,a.symm,c,ite_true]
    rw [←t.edge _ _ a];ring
  simp [D,di,dj,a,a.symm,b,c]

def Q (i j k l : V) := t.w k l - t.D i k l - t.D j k l
lemma Q12 (i j k l : V) : t.Q i j k l = t.Q j i k l := by unfold Q;ring
lemma Q34 (i j k l : V) : t.Q i j k l = t.Q i j l k := by
  unfold Q; rw [t.sym k l,t.Dsym i k l,t.Dsym j k l]
lemma Qpair {i j : V} (a : G.Adj i j) (k : V) :
    t.Q i j k k = t.D k i j := by
  rw [Q,t.Dii,t.Dii,t.Hsym i k,t.Hsym j k,t.De _ a]
lemma Qfirst (g : Sparse G) {i j : V} (a : G.Adj i j) (l : V) :
    t.Q i j i l = t.D i j l := by
  rw [Q,t.Dfirst,eq_neg_of_add_eq_zero_left (t.cancel g a l)];ring
end Data

namespace Data
variable (t : Data G)
lemma Qdis {i j k l : V} (a : G.Adj i j) (b : G.Adj k l) :
    t.Q i j k l = t.Q k l i j := by
  rw [Q,Q,t.De _ b,t.De _ b,t.De _ a,t.De _ a,t.Hsym k i,t.Hsym k j,
    t.Hsym l i,t.Hsym l j]
  rw [show t.w i j = t.c-t.w i i-t.w j j by rw [←t.edge _ _ a];ring,
      show t.w k l = t.c-t.w k k-t.w l l by rw [←t.edge _ _ b];ring]
  ring

lemma Qpath (g : Sparse G) {i j k l : V} (a : G.Adj i j) (b : G.Adj i k)
    (d : j ≠ k) (di : i ≠ l) (e : G.Adj j l) (n : ¬G.Adj k l) :
    t.Q i j k l = t.Q i k j l := by
  have jk := g.tri _ _ _ a.symm b
  have il := g.tri _ _ _ a e
  have kl : k ≠ l := by rintro rfl;exact jk e
  rw [Q,Q,t.De _ e,t.De _ e,t.H1 a,t.H2 g a e di,
      t.H2 g b.symm a d.symm,t.H3 g b.symm a e n]
  simp only [D,kl,n,ite_false,b,il,jk,e,ite_true]
  rw [show t.w i j = t.c-t.w i i-t.w j j by rw [←t.edge _ _ a];ring,
      show t.w j l = t.c-t.w j j-t.w l l by rw [←t.edge _ _ e];ring];ring

lemma Qshare (g : Sparse G) {i j : V} (a : G.Adj i j) {k : V} (b : G.Adj i k)
    (l : V) : t.Q i j k l = t.Q i k j l := by
  by_cases d : j=k
  · subst k;rfl
  have jk := g.tri _ _ _ a.symm b
  have kj := g.tri _ _ _ b.symm a
  by_cases il : i=l
  · subst l;rw [t.Q34,t.Qfirst g a,t.Dsym,t.Q34 i k,t.Qfirst g b]
  by_cases jl : j=l
  · subst l;rw [t.Q34,t.Q12,t.Qfirst g a.symm,t.Qpair b]
  by_cases kl : k=l
  · subst l;rw [t.Qpair a,t.Q34 i k,t.Q12 i k,t.Qfirst g b.symm]
  by_cases e : G.Adj j l
  · by_cases f : G.Adj k l
    · rw [Q,Q,t.De _ f,t.De _ f,t.De _ e,t.De _ e,t.H1 a,t.H1 b,t.H1 e,t.H1 f,
        t.Hsym k j]
      rw [show t.w i j = t.c-t.w i i-t.w j j by rw [←t.edge _ _ a];ring,
          show t.w i k = t.c-t.w i i-t.w k k by rw [←t.edge _ _ b];ring,
          show t.w j l = t.c-t.w j j-t.w l l by rw [←t.edge _ _ e];ring,
          show t.w k l = t.c-t.w k k-t.w l l by rw [←t.edge _ _ f];ring];ring
    · exact t.Qpath g a b d il e f
  by_cases f : G.Adj k l
  · exact (t.Qpath g b a (Ne.symm d) il f e).symm
  simp only [Q,D,kl,jl,f,e,b,a,jk,kj,ite_true,ite_false];ring

def active (G : SimpleGraph V) (i j : V) := i=j ∨ G.Adj i j
def val (i j k l : V) : K := if i=j then t.D i k l else t.Q i j k l
def candidate (i j k l : V) (z : K) : Prop := active G i j ∧ z=t.val i j k l
def choices (i j k l : V) (z : K) : Prop :=
  t.candidate i j k l z ∨ t.candidate i k j l z ∨ t.candidate i l j k z ∨
  t.candidate j k i l z ∨ t.candidate j l i k z ∨ t.candidate k l i j z

lemma cand12 (i j k l : V) (z : K) : t.candidate i j k l z ↔ t.candidate j i k l z := by
  by_cases a : i=j
  · subst j;rfl
  have h : G.Adj i j ↔ G.Adj j i := ⟨fun e => e.symm,fun e => e.symm⟩
  simp [candidate,active,val,h,a,Ne.symm a,t.Q12 i j]
lemma val34 (i j k l : V) : t.val i j k l = t.val i j l k := by
  simp only [val,t.Dsym i k l,t.Q34 i j k l]
lemma cand34 (i j k l : V) (z : K) : t.candidate i j k l z ↔ t.candidate i j l k z := by
  unfold candidate;rw [t.val34 i j k l]
lemma vshare (g : Sparse G) {i j k : V} (a : active G i j) (b : active G i k)
    (l : V) : t.val i j k l = t.val i k j l := by
  rcases a with rfl | a <;> rcases b with rfl | b
  · rfl
  · simp [val,b.ne,t.Qfirst g b]
  · simp [val,a.ne,t.Qfirst g a]
  · simp only [val,a.ne,b.ne,ite_false,t.Qshare g a b l]
lemma vdis {i j k l : V} (a : active G i j) (b : active G k l) :
    t.val i j k l = t.val k l i j := by
  rcases a with rfl | a <;> rcases b with rfl | b
  · simp [val,t.Hsym i k]
  · simp [val,b.ne,t.Qpair b]
  · simp [val,a.ne,t.Qpair a]
  · simp only [val,a.ne,b.ne,ite_false,t.Qdis a b]

def pick (p : K → Prop) := if h : ∃ z, p z then Classical.choose h else 0
def M (i j k l : V) := pick (t.choices i j k l)

lemma M12 (i j k l : V) : t.M i j k l = t.M j i k l := by
  unfold M;congr 1;funext z;apply propext;unfold choices
  rw [t.cand12 i j k l,t.cand34 k l i j];tauto
lemma M23 (i j k l : V) : t.M i j k l = t.M i k j l := by
  unfold M;congr 1;funext z;apply propext;unfold choices
  rw [t.cand12 j k i l,t.cand34 i l j k];tauto
lemma M34 (i j k l : V) : t.M i j k l = t.M i j l k := by
  unfold M;congr 1;funext z;apply propext;unfold choices
  rw [t.cand12 k l i j,t.cand34 i j k l];tauto

lemma fixed (g : Sparse G) {i j : V} (a : active G i j) (k l : V) :
    t.M i j k l = t.val i j k l := by
  have e : ∃ z, t.choices i j k l z := ⟨_,Or.inl ⟨a,rfl⟩⟩
  have w : t.choices i j k l (t.M i j k l) := by
    unfold M pick; rw [dite_eq_left e];exact Classical.choose_spec e
  have y := (t.cand12 _ _ _ _ _).mp (show t.candidate i j k l (t.val i j k l) from ⟨a,rfl⟩)
  rcases w with ⟨_,h⟩|⟨b,h⟩|⟨b,h⟩|⟨b,h⟩|⟨b,h⟩|⟨b,h⟩
  · exact h
  · exact h.trans (t.vshare g b a l)
  · rw [h,t.vshare g b a k,t.val34]
  · exact h.trans ((t.vshare g b y.1 l).trans y.2.symm)
  · exact h.trans ((t.vshare g b y.1 k).trans ((t.val34 j i l k).trans y.2.symm))
  · exact h.trans (t.vdis b a)

lemma Mrep (g : Sparse G) (i k l : V) : t.M i i k l = t.D i k l := by
  rw [t.fixed g (Or.inl rfl)];simp [val]
lemma Mrel (g : Sparse G) {i j : V} (a : G.Adj i j) (k l : V) :
    t.M k l i i + t.M k l i j + t.M k l j j = t.w k l := by
  have swap (s u v x : V) : t.M s u v x = t.M v x s u := by
    rw [t.M23,t.M12,t.M34 v s u x,t.M23 v s x u]
  rw [swap k l i i, swap k l i j,swap k l j j,t.Mrep g,t.Mrep g,t.fixed g (Or.inr a)]
  simp only [val,a.ne,ite_false,Q];ring

def shift (g : Sparse G) (i j : V) : Data G where
  c := t.w i j
  w := t.M i j
  sym := t.M34 i j
  edge := fun _ _ e => t.Mrel g e i j

def score : List V → K
  | [] => t.c
  | [i,j] => t.w i j
  | [i,j,k,l] => t.M i j k l
  | _ => 0

lemma scorePerm {l l' : List V} (p : l.Perm l') :
    ∀ z : List V, t.score (z++l) = t.score (z++l') := by
  induction p with
  | nil => intro; rfl
  | cons i _ ih => intro z; simpa using ih (z++[i])
  | trans _ _ ih jh => intro z; exact (ih z).trans (jh z)
  | swap i j l =>
    intro z
    rcases z with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e,r⟩⟩⟩⟩⟩
    · rcases l with _ | ⟨c, _ | ⟨d, _ | ⟨e,r⟩⟩⟩
      · exact t.sym j i
      · rfl
      · exact t.M12 j i c d
      · rfl
    · rcases l with _ | ⟨c, _ | ⟨d,r⟩⟩
      · rfl
      · exact t.M23 a j i c
      · rfl
    · rcases l with _ | ⟨c,r⟩
      · exact t.M34 a b j i
      · rfl
    · rfl
    · rfl
    · rfl

def moment : Multiset V → K :=
  Quot.lift (score t) (fun _ _ p => scorePerm t p [])

def T : P V →ₗ[K] K :=
  (Finsupp.linearCombination K (fun s : V →₀ ℕ => moment t s.toMultiset)).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

lemma onMono (s : V →₀ ℕ) (c : K) :
    T t (monomial s c) = c * moment t s.toMultiset := by
  change Finsupp.linearCombination K (fun u : V →₀ ℕ => moment t u.toMultiset)
    (Finsupp.single s c) = _
  rw [Finsupp.linearCombination_single]; rfl

lemma join (i : V) (s : V →₀ ℕ) (c : K) :
    X i * monomial s c = monomial (Finsupp.single i 1 + s) c := by
  rw [monomial_single_add, pow_one]

@[simp] lemma T1 (i : V) : T t (X i) = 0 := by
  rw [MvPolynomial.X, onMono, Finsupp.toMultiset_single, one_nsmul, one_mul]; rfl
@[simp] lemma T2 (i j : V) : T t (X i * X j) = t.w i j := by
  change T t (X i * monomial (Finsupp.single j 1) 1) = _
  rw [join, onMono]
  simp only [Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul, one_mul]
  rfl
@[simp] lemma T3 (i j k : V) : T t (X i * (X j * X k)) = 0 := by
  change T t (X i * (X j * monomial (Finsupp.single k 1) 1)) = _
  rw [join, join, onMono]
  simp only [Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul, one_mul]
  rfl
@[simp] lemma T4 (i j k l : V) : T t (X i * (X j * (X k * X l))) = t.M i j k l := by
  change T t (X i * (X j * (X k * monomial (Finsupp.single l 1) 1))) = _
  rw [join, join, join, onMono]
  simp only [Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul, one_mul]
  rfl

@[simp] lemma T0 : t.T 1 = t.c := by
  rw [MvPolynomial.one_def,onMono,Finsupp.toMultiset_zero,one_mul]; rfl
lemma shiftScore (g : Sparse G) (i j : V) (s : Multiset V) (h : s.card ≤ 3) :
    moment t ({i} + ({j} + s)) = moment (t.shift g i j) s := by
  induction s using Quot.inductionOn with
  | _ l =>
    change l.length ≤ 3 at h
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c,_ | ⟨d,s⟩⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · simp at h; omega

/-- The product degree condition is checked before reduction. It forces
    the input of every legal mulX step to be supported in degree at most 3. -/
lemma twoSteps (g : Sparse G) (i j : V) (f : P V) (h : (X j * f).totalDegree ≤ 4) :
    T t (X i * (X j * f)) = T (t.shift g i j) f := by
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [Finset.mul_sum, Finset.mul_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hs' : Finsupp.single j 1 + s ∈ (X j * f).support := by
    rw [MvPolynomial.mem_support_iff, coeff_X_mul]
    exact MvPolynomial.mem_support_iff.mp hs
  have hl : (Finsupp.single j 1 + s).toMultiset.card ≤ 4 := by
    rw [Finsupp.card_toMultiset]; exact (le_totalDegree hs').trans h
  simp only [Finsupp.toMultiset_add,Finsupp.toMultiset_single,one_nsmul,
    Multiset.card_add,Multiset.card_singleton] at hl
  rw [join,join,onMono,onMono]
  simp only [Finsupp.toMultiset_add,Finsupp.toMultiset_single,one_nsmul]
  rw [shiftScore t g i j _ (by omega)]

private lemma three : (3 : P V) = 0 := by
  simpa only [map_ofNat, map_zero] using congrArg (C : K →+* P V) (show (3 : K) = 0 by decide)

private lemma crossEq (i j : V) :
    ((X i-X j)^2 : P V) = X i*X i + X i*X j + X j*X j := by
  calc
    _ = X i*X i + X i*X j + X j*X j - 3*(X i*X j) := by ring
    _ = _ := by rw [three,zero_mul,sub_zero]

/-- The invariant keeps both the test and every once-shifted test.
    It is preserved by derivations of arbitrary length. -/
lemma invariant (g : Sparse G) {f : P V} (h : PC3Derivable (color3System G) 4 f) :
    ∀ t : Data G, T t f = 0 ∧ ∀ i, T t (X i * f) = 0 := by
  induction h with
  | ax hp _ =>
    intro t
    rcases hp with ⟨j,rfl⟩ | ⟨i,j,e,rfl⟩
    · rw [show (X j ^ 3 : P V) = X j * (X j * X j) by ring]
      constructor
      · simp
      · intro i
        simp only [mul_sub,map_sub,T4,T2]
        rw [t.M12,t.M23 j i,t.Mrep g,t.Dsym,t.Dfirst,t.sym j i,sub_self]
    · rw [crossEq]
      constructor
      · simp [t.edge _ _ e]
      · intro i; simp [mul_sub,mul_add]
  | zero => intro t; simp
  | add _ _ h₁ h₂ =>
    intro t
    constructor
    · rw [map_add,(h₁ t).1,(h₂ t).1,add_zero]
    · intro i; rw [mul_add,map_add,(h₁ t).2,(h₂ t).2,add_zero]
  | smul c _ ih =>
    intro t
    constructor
    · rw [map_smul,(ih t).1,smul_zero]
    · intro i; rw [mul_smul_comm,map_smul,(ih t).2,smul_zero]
  | mulX j _ bound ih =>
    intro t
    refine ⟨(ih t).2 j,fun i => ?_⟩
    rw [twoSteps t g i j _ bound]
    exact (ih _).1


end Data

def unitTest (G : SimpleGraph V) : Data G where
  c := 1
  w := fun i j => if i=j then 0 else 1
  sym := fun i j => by by_cases h : i=j <;> simp [h,Ne.symm]
  edge := fun i j e => by simp [e.ne]

theorem noDegreeFour (g : Sparse G) : ¬PC3Refutable (color3System G) 4 := by
  intro h
  have eq := (Data.invariant g h (unitTest G)).1
  rw [Data.T0] at eq
  exact one_ne_zero (α := K) eq

end Quartic208
theorem PEqualNP.Outside.L_pcx_761 :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ a b c : Fin n, G.Adj a b → G.Adj b c → ¬ G.Adj a c) →
      (∀ a b c d e : Fin n, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → ¬ G.Adj e a) →
      ¬ PC3Refutable (color3System G) 4 :=
  fun _ _ a b => Quartic208.noDegreeFour ⟨a,b⟩
end

#print axioms PEqualNP.Outside.L_pcx_761
end

-- source Winding208
section

/-! Three-colour winding along an odd cycle cannot change across a shadow level.
    This is a purely combinatorial argument, separate from the PC3 lower bound. -/
open PEqualNP.ProofComplexity
namespace Winding208
abbrev K := ZMod 3
def step (x y : K) : ℤ := if x.val < y.val then 1 else -1
def total (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => total f n + f n

lemma opposite : ∀ x y : K, x ≠ y → step x y + step y x = 0 := by decide +kernel
lemma square : ∀ x y z w : K, x ≠ y → y ≠ z → x ≠ w → w ≠ z →
    step x y + step y z = step x w + step w z := by decide +kernel

lemma rot (f : ℕ → ℤ) (k : ℕ) (p : f k = f 0) :
    total (fun i => f (i+1)) k = total f k := by
  suffices h : ∀ n, total (fun i => f (i+1)) n + f 0 = total f n + f n by
    have := h k; omega
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [total];omega
lemma splitSum (f g : ℕ → ℤ) (k : ℕ) :
    total (fun i => f i + g i) k = total f k + total g k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [total,ih];omega

def W (k : ℕ) (f g : ℕ → K) : ℤ :=
  total (fun i => step (f i) (g (i+1))) k + total (fun i => step (g i) (f (i+1))) k
def compat (f g : ℕ → K) : Prop :=
  ∀ i, f i ≠ g (i+1) ∧ g i ≠ f (i+1)
def periodic (k : ℕ) (f : ℕ → K) : Prop := ∀ i, f (k+i) = f i

lemma repack {k : ℕ} {f g : ℕ → K} (p : periodic k f) (q : periodic k g) :
    W k f g = total (fun i => step (f i) (g (i+1)) + step (g (i+1)) (f (i+1+1))) k := by
  rw [splitSum (fun i => step (f i) (g (i+1))) (fun i => step (g (i+1)) (f (i+1+1)))]
  have h : step (g k) (f (k+1)) = step (g 0) (f (0+1)) := by
    rw [p 1,show g k = g 0 by simpa using q 0]
  exact congrArg (fun z => total (fun i => step (f i) (g (i+1))) k + z)
    (rot (fun i => step (g i) (f (i+1))) k h).symm

lemma transport {k : ℕ} {f g h : ℕ → K} (p : periodic k f) (q : periodic k g) (s : periodic k h)
    (a : compat g f) (b : compat f h) : W k g f = W k f h := by
  rw [show W k g f = W k f g by unfold W;omega,repack p q,repack p s]
  congr 2;funext i
  exact square _ _ _ _ (a i).2 (a (i+1)).1 (b i).1 (b (i+1)).2

lemma topZero {k : ℕ} {f : ℕ → K} (p : periodic k f) (z : K)
    (a : compat f (fun _ => z)) : W k f (fun _ => z) = 0 := by
  have h := rot (fun i => step z (f i)) k (by simpa using congrArg (step z) (p 0))
  unfold W
  rw [h,←splitSum]
  have e : (fun i => step (f i) z + step z (f i)) = (fun _ => (0 : ℤ)) := by
    funext i;exact opposite _ _ (a i).1
  rw [e]
  suffices t : ∀ n, total (fun _ => 0) n = 0 from t k
  intro n;induction n with
  | zero => rfl
  | succ n ih => simp [total,ih]

lemma bottom {k : ℕ} (odd : k%2=1) (f : ℕ → K) : W k f f ≠ 0 := by
  have par (n : ℕ) : total (fun i => step (f i) (f (i+1))) n % 2 = (n:ℤ)%2 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [total, Nat.cast_succ];unfold step at *; split <;> omega
  have := par k; unfold W; omega

lemma stack {r k : ℕ} (hr : 1 ≤ r) (odd : k%2=1) (f : ℕ → ℕ → K) (z : K)
    (p : ∀ t, periodic k (f t)) (a : compat (f 0) (f 0))
    (b : ∀ t, t < r → compat (f t) (f (t+1))) (last : f r = fun _ => z) : False := by
  have same (t : ℕ) (h : t<r) : W k (f 0) (f 0) = W k (f t) (f (t+1)) := by
    induction t with
    | zero => exact transport (p 0) (p 0) (p 1) a (b 0 h)
    | succ t ih =>
      exact (ih (by omega)).trans (transport (p _) (p _) (p _) (b t (by omega)) (b _ h))
  have h := same (r-1) (by omega)
  have h' := b (r-1) (by omega)
  rw [show r-1+1=r by omega,last] at h h'
  exact bottom odd (f 0) (h.trans (topZero (p _) z h'))

theorem uncolorable (k r : ℕ) (hk : 3 ≤ k) (odd : k%2=1) (hr : 1 ≤ r) :
    ¬∃ c : Fin (r*k+1) → ZMod 3, ∀ u v, (genMycielski k r).Adj u v → c u ≠ c v := by
  rintro ⟨c,hc⟩
  have pos : 0 < k := by omega
  have lim (t i : ℕ) (h : t<r) : t*k + i%k < r*k := by
    have a := Nat.mul_le_mul_right k (show t+1 ≤ r by omega)
    rw [Nat.succ_mul] at a;have := Nat.mod_lt i pos;omega
  let a : Fin (r*k+1) := ⟨r*k, by omega⟩
  let v : ℕ → ℕ → Fin (r*k+1) := fun t i =>
    if h : t < r then ⟨t*k + i%k, Nat.lt_succ_of_lt (lim t i h)⟩ else a
  have atv (t i : ℕ) (h : t<r) : (v t i).val = t*k+i%k := by simp [v,h]
  have div (t i : ℕ) (h : t<r) : (v t i).val / k = t := by
    rw [atv t i h,Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt (Nat.mod_lt i pos),Nat.zero_add]
  have md (t i : ℕ) (h : t<r) : (v t i).val % k = i%k := by simp [atv t i h]
  have cyc (i : ℕ) : cycleAdj k (i%k) ((i+1)%k) := Or.inl (Nat.mod_add_mod ..)
  have link (t : ℕ) (ht : t < r) (i j : ℕ) (s : cycleAdj k (i%k) (j%k)) :
      (genMycielski k r).Adj (v t i) (v (t+1) j) := by
    have l : (v t i).val < r*k := by rw [atv t i ht];exact lim t i ht
    by_cases ht' : t+1<r
    · have m : (v (t+1) j).val < r*k := by rw [atv _ _ ht'];exact lim _ _ ht'
      refine ⟨?_,Or.inr (Or.inl ⟨l,m,Or.inl ?_,?_⟩)⟩
      · intro e;have := div t i ht;rw [e,div _ _ ht'] at this;omega
      · rw [div _ _ ht,div _ _ ht']
      · rw [md _ _ ht,md _ _ ht'];exact s
    · have eq : (v (t+1) j).val = r*k := by simp [v,ht',a]
      exact ⟨by intro e;rw [e,eq] at l;omega,Or.inr (Or.inr (Or.inr ⟨eq,l,by rw [div _ _ ht];omega⟩))⟩
  apply stack (k:=k) hr odd (fun t i => c (v t i)) (c a)
  · intro t i;apply congrArg c;apply Fin.ext
    by_cases h : t<r
    · rw [atv t _ h,atv t _ h];simp
    · simp [v,h]
  · intro i
    have le (i : ℕ) : (v 0 i).val = i%k := by rw [atv _ _ hr];simp
    have edge : (genMycielski k r).Adj (v 0 i) (v 0 (i+1)) := by
      refine ⟨?_,Or.inl ⟨by rw [le];exact Nat.mod_lt _ pos,by rw [le];exact Nat.mod_lt _ pos,
        by rw [le,le];exact cyc i⟩⟩
      intro e
      have eq := congrArg Fin.val e
      rw [le,le] at eq
      have hi := Nat.mod_lt i pos
      have aux : (i%k + 1) % k = i % k := (Nat.mod_add_mod ..).trans eq.symm
      by_cases h : i%k+1 < k
      · rw [Nat.mod_eq_of_lt h] at aux;omega
      · rw [show i%k+1=k by omega,Nat.mod_self] at aux;omega
    exact ⟨hc _ _ edge,hc _ _ edge⟩
  · intro t ht i
    exact ⟨hc _ _ (link t ht i _ (cyc i)),hc _ _ (link t ht _ i (Or.symm (cyc i))).symm⟩
  · funext i;simp [v]
end Winding208

theorem PEqualNP.Outside.L_pcx_756 :
    ∀ r : ℕ, 1 ≤ r → ¬ ∃ c : Fin (r * (2 * r + 1) + 1) → ZMod 3, ∀ u v,
    (genMycielski (2 * r + 1) r).Adj u v → c u ≠ c v :=
  fun r hr => Winding208.uncolorable _ _ (by omega) (by omega) hr

#print axioms PEqualNP.Outside.L_pcx_756

namespace Winding208

lemma cycleStep {k i j : ℕ} (_hk : 0<k) (hi : i<k) (hj : j<k) (e : cycleAdj k i j) :
    ∃ z : ℤ, (i:ℤ) - j + k*z = 1 ∨ (i:ℤ) - j + k*z = -1 := by
  rcases e with a|a
  · by_cases h : i+1 < k
    · rw [Nat.mod_eq_of_lt h] at a;exact ⟨0,Or.inr (by rw [mul_zero];omega)⟩
    · rw [show i+1=k by omega, Nat.mod_self] at a
      exact ⟨-1,Or.inr (by rw [mul_neg_one];omega)⟩
  · by_cases h : j+1 < k
    · rw [Nat.mod_eq_of_lt h] at a;exact ⟨0,Or.inl (by rw [mul_zero];omega)⟩
    · rw [show j+1=k by omega, Nat.mod_self] at a
      exact ⟨1,Or.inl (by rw [mul_one];omega)⟩

lemma noCycle5 {k a b c d e : ℕ} (hk : 7≤k) (ha : a<k) (hb : b<k)
    (hc : c<k) (hd : d<k) (he : e<k) (ab : cycleAdj k a b) (bc : cycleAdj k b c)
    (cd : cycleAdj k c d) (de : cycleAdj k d e) (ea : cycleAdj k e a) : False := by
  have pos : 0 < k := by omega
  obtain ⟨p,hp⟩ := cycleStep pos ha hb ab
  obtain ⟨q,hq⟩ := cycleStep pos hb hc bc
  obtain ⟨s,hs⟩ := cycleStep pos hc hd cd
  obtain ⟨t,ht⟩ := cycleStep pos hd he de
  obtain ⟨u,hu⟩ := cycleStep pos he ha ea
  let z := p+q+s+t+u
  have eq : (k:ℤ)*z = k*p+k*q+k*s+k*t+k*u := by unfold z;ring
  have big : (k:ℤ)*z ≤ -(k:ℤ) ∨ (k:ℤ)*z=0 ∨ (k:ℤ) ≤ (k:ℤ)*z := by
    rcases lt_trichotomy z 0 with l|l|l
    · left;simpa using mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) (show (0:ℤ) ≤ k by omega)
    · right;left;rw [l,mul_zero]
    · right;right;simpa using mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) (show (0:ℤ) ≤ k by omega)
  omega

lemma height {k r : ℕ} (hk : 0<k) {i j : Fin (r*k+1)} (e : (genMycielski k r).Adj i j) :
    i.val/k + 1 = j.val/k ∨ j.val/k + 1 = i.val/k ∨ (i.val/k = 0 ∧ j.val/k = 0) := by
  rcases e.2 with ⟨a,b,_⟩|⟨_,_,p,_⟩|⟨a,_,q⟩|⟨a,_,q⟩
  · exact Or.inr (Or.inr ⟨Nat.div_eq_of_lt a,Nat.div_eq_of_lt b⟩)
  · exact p.imp_right Or.inl
  · right;left;rw [a,Nat.mul_div_cancel _ hk,q]
  · left;rw [a,Nat.mul_div_cancel _ hk,q]

lemma project {k r : ℕ} {i j : Fin (r*k+1)} (e : (genMycielski k r).Adj i j)
    (a : i.val ≠ r*k) (b : j.val ≠ r*k) : cycleAdj k (i.val%k) (j.val%k) := by
  rcases e.2 with ⟨x,y,p⟩|⟨_,_,_,p⟩|⟨x,_⟩|⟨y,_⟩
  · rw [Nat.mod_eq_of_lt x,Nat.mod_eq_of_lt y];exact p
  · exact p
  · exact (a x).elim
  · exact (b y).elim

set_option maxHeartbeats 2000000 in
lemma noFive {k r : ℕ} (hk : 7 ≤ k) (hr : 3 ≤ r) (a b c d e : Fin (r*k+1))
    (ab : (genMycielski k r).Adj a b) (bc : (genMycielski k r).Adj b c)
    (cd : (genMycielski k r).Adj c d) (de : (genMycielski k r).Adj d e) :
    ¬(genMycielski k r).Adj e a := by
  intro ea
  have pos : 0<k := by omega
  by_cases apex : a.val=r*k ∨ b.val=r*k ∨ c.val=r*k ∨ d.val=r*k ∨ e.val=r*k
  · have H : a.val/k=r ∨ b.val/k=r ∨ c.val/k=r ∨ d.val/k=r ∨ e.val/k=r := by
      rcases apex with p|p|p|p|p <;> simp [p,Nat.mul_div_cancel _ pos]
    clear apex
    have u := height pos ab
    have v := height pos bc
    have w := height pos cd
    have x := height pos de
    have y := height pos ea
    omega
  simp only [not_or] at apex
  obtain ⟨ha,hb,hc,hd,he⟩ := apex
  exact noCycle5 hk (Nat.mod_lt _ pos) (Nat.mod_lt _ pos) (Nat.mod_lt _ pos) (Nat.mod_lt _ pos)
    (Nat.mod_lt _ pos) (project ab ha hb) (project bc hb hc) (project cd hc hd)
    (project de hd he) (project ea he ha)
end Winding208
open PEqualNP.ProofComplexity

/-- An infinite family which is not three-colourable and cannot be refuted
    at unreduced degree at most four in the specified PC3 calculus. -/
theorem Section208.layered (k r : ℕ) (hk : 7 ≤ k) (ho : k%2=1) (hr : 3 ≤ r) :
    (¬ ∃ c : Fin (r*k+1) → ZMod 3, ∀ u v, (genMycielski k r).Adj u v → c u ≠ c v) ∧
    ¬ PC3Refutable (color3System (genMycielski k r)) 4 := by
  refine ⟨Winding208.uncolorable _ _ (by omega) ho (by omega),Quartic208.noDegreeFour ?_⟩
  refine ⟨?_, Winding208.noFive hk hr⟩
  intro i j l a b c
  exact Winding208.noFive hk hr i j i j l a a.symm a b c.symm

theorem PEqualNP.Outside.L_pcx_753 :
    (¬ ∃ c : Fin 22 → ZMod 3, ∀ u v, (genMycielski 7 3).Adj u v → c u ≠ c v) ∧
    ¬ PC3Refutable (color3System (genMycielski 7 3)) 4 :=
  Section208.layered 7 3 (by decide) (by decide) (by decide)

#print axioms Section208.layered
#print axioms PEqualNP.Outside.L_pcx_753
end

-- source AuditPC
section

-- Exact types transcribed from the public JSON statements, without extra parameters.
example : ¬ PEqualNP.ProofComplexity.PC3Refutable (PEqualNP.ProofComplexity.color3System (PEqualNP.ProofComplexity.genMycielski 5 2)) 3 :=
  PEqualNP.Outside.L_pcx_751

example : PEqualNP.ProofComplexity.PC3Refutable (PEqualNP.ProofComplexity.color3System (PEqualNP.ProofComplexity.genMycielski 5 2)) 4 :=
  PEqualNP.Outside.L_pcx_752

example : (¬ ∃ c : Fin 22 → ZMod 3, ∀ u v, (PEqualNP.ProofComplexity.genMycielski 7 3).Adj u v → c u ≠ c v) ∧ ¬ PEqualNP.ProofComplexity.PC3Refutable (PEqualNP.ProofComplexity.color3System (PEqualNP.ProofComplexity.genMycielski 7 3)) 4 :=
  PEqualNP.Outside.L_pcx_753

example : ∀ r : ℕ, 1 ≤ r → ¬ ∃ c : Fin (r * (2 * r + 1) + 1) → ZMod 3, ∀ u v, (PEqualNP.ProofComplexity.genMycielski (2 * r + 1) r).Adj u v → c u ≠ c v :=
  PEqualNP.Outside.L_pcx_756

example : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (∀ a b c : Fin n, G.Adj a b → G.Adj b c → ¬ G.Adj a c) → ¬ PEqualNP.ProofComplexity.PC3Refutable (PEqualNP.ProofComplexity.color3System G) 3 :=
  PEqualNP.Outside.L_pcx_758

example : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (∀ a b c : Fin n, G.Adj a b → G.Adj b c → ¬ G.Adj a c) → (∀ a b c d e : Fin n, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → ¬ G.Adj e a) → ¬ PEqualNP.ProofComplexity.PC3Refutable (PEqualNP.ProofComplexity.color3System G) 4 :=
  PEqualNP.Outside.L_pcx_761

example : ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → PEqualNP.ProofComplexity.PC3Refutable (PEqualNP.ProofComplexity.color3System (PEqualNP.ProofComplexity.genMycielski k 2)) 4 :=
  PEqualNP.Outside.L_pcx_763

#print axioms PEqualNP.Outside.L_pcx_751
#print axioms PEqualNP.Outside.L_pcx_752
#print axioms PEqualNP.Outside.L_pcx_753
#print axioms PEqualNP.Outside.L_pcx_756
#print axioms PEqualNP.Outside.L_pcx_758
#print axioms PEqualNP.Outside.L_pcx_761
#print axioms PEqualNP.Outside.L_pcx_763
#print axioms Section208.oddLift
#print axioms Section208.exactDegree
#print axioms Section208.layered
#print axioms Winding208.uncolorable
#print axioms Quartic208.noDegreeFour
#check Section208.exactDegree
#check Section208.layered
end

-- source Base209
section

/-! Strict PC3. All auxiliary operations here are derived from the five rules. -/
open MvPolynomial PEqualNP.ProofComplexity
noncomputable section
namespace Research209
abbrev K := ZMod 3
abbrev P (V : Type) := MvPolynomial V K
variable {V : Type} {F : Set (P V)} {D : ℕ} {f g : P V}

lemma three : (3 : P V) = 0 := by
  simpa only [map_ofNat, map_zero] using congrArg (C : K →+* P V) (show (3 : K) = 0 by decide)

lemma minus (h : PC3Derivable F D f) (j : PC3Derivable F D g) :
    PC3Derivable F D (f-g) := by
  simpa [sub_eq_add_neg] using h.add (j.smul (-1))

lemma cmul (c : K) (h : PC3Derivable F D f) :
    PC3Derivable F D (C c * f) := by simpa only [C_mul'] using h.smul c

lemma subdeg (i j : V) : (X i - X j : P V).totalDegree ≤ 1 :=
  (totalDegree_sub ..).trans (by simp)

lemma deg_of_mulX (i : V) (hf : f ≠ 0) :
    f.totalDegree + 1 ≤ (X i * f).totalDegree := by
  rw [totalDegree_eq f]
  have ne : f.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simpa using hf)
  obtain ⟨s,hs,hsup⟩ := Finset.exists_mem_eq_sup f.support ne
    (fun m => (Finsupp.toMultiset m).card)
  rw [hsup]
  have hx : Finsupp.single i 1 + s ∈ (X i * f).support := by
    rw [MvPolynomial.mem_support_iff, coeff_X_mul]
    exact MvPolynomial.mem_support_iff.mp hs
  have ht : (Finsupp.single i 1 + s).toMultiset.card ≤ (X i * f).totalDegree := by
    rw [totalDegree_eq]
    exact Finset.le_sup (f := fun m => (Finsupp.toMultiset m).card) hx
  simpa only [Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul,
    Multiset.card_add, Multiset.card_singleton, Nat.add_comm] using ht

/-- Induction through actual support, avoiding a hidden degree increase at a cancellation. -/
lemma support_sum (R : P V → Prop) (hz : R 0)
    (plus : ∀ a b, R a → R b → R (a+b)) (p : P V)
    (mo : ∀ a : P V, a.totalDegree ≤ p.totalDegree →
       (∃ m c, a = monomial m c) → R a) : R p := by
  suffices h : R (∑ m ∈ p.support, monomial m (p.coeff m)) by
    rwa [← p.as_sum] at h
  refine Finset.sum_induction _ _ plus hz ?_
  intro m hm
  refine mo _ ?_ ⟨m,_,rfl⟩
  rw [totalDegree_monomial _ (MvPolynomial.mem_support_iff.mp hm)]
  exact le_totalDegree hm

/-- Multiplication by an arbitrary polynomial with an explicit degree budget. -/
theorem times (h : PC3Derivable F D f) (q : P V)
    (bd : q.totalDegree + f.totalDegree ≤ D) : PC3Derivable F D (q*f) := by
  apply support_sum (fun t => PC3Derivable F D (t*f)) (by simp; exact .zero)
    (by intro a b ha hb; rw [add_mul]; exact ha.add hb) q
  rintro a ha ⟨m,c,rfl⟩
  have hm : ∀ t b, (monomial t b : P V).totalDegree + f.totalDegree ≤ D →
      PC3Derivable F D (monomial t b * f) := by
    apply induction_on_monomial (motive := fun x : P V => x.totalDegree + f.totalDegree ≤ D →
      PC3Derivable F D (x*f))
    · intro b _; exact cmul b h
    · intro p i ih hb
      by_cases hp : p = 0
      · rw [hp,zero_mul,zero_mul]; exact .zero
      rw [mul_comm p] at hb ⊢
      rw [mul_assoc]
      have hi := deg_of_mulX i hp
      apply (ih (by omega)).mulX
      exact (totalDegree_mul ..).trans (by rw [totalDegree_X]; have := totalDegree_mul p f; omega)
  exact hm _ _ (by omega)

lemma affineDeg (v : V → P V) (hv : ∀ i, (v i).totalDegree ≤ 1) (p : P V) :
    (aeval v p).totalDegree ≤ p.totalDegree := by
  apply support_sum (fun t => (aeval v t).totalDegree ≤ p.totalDegree)
    (by simp) (by
      intro a b ha hb; rw [map_add]; exact (totalDegree_add ..).trans (max_le ha hb)) p
  rintro a ha ⟨m,c,rfl⟩
  refine le_trans ?_ ha
  apply induction_on_monomial (motive := fun t : P V => (aeval v t).totalDegree ≤ t.totalDegree)
  · intro b; simp
  · intro t i ih
    by_cases ht : t = 0
    · simp [ht]
    rw [mul_comm t,map_mul,aeval_X]
    exact (totalDegree_mul ..).trans (by have := hv i; have := deg_of_mulX i ht; omega)

lemma edgeD (G : SimpleGraph V) {u v : V} (e : G.Adj u v) (hd : 2 ≤ D) :
    PC3Derivable (color3System G) D ((X u - X v)^2-1) :=
  .ax (Or.inr ⟨u,v,e,rfl⟩) ((totalDegree_sub ..).trans
    (max_le ((totalDegree_pow ..).trans (by have := subdeg u v; omega)) (by simp)))

lemma fieldD (G : SimpleGraph V) (i : V) (hd : 3 ≤ D) :
    PC3Derivable (color3System G) D (X i^3-X i) :=
  .ax (Or.inl ⟨i,rfl⟩) ((totalDegree_sub ..).trans (by simp; omega))

lemma diffD (G : SimpleGraph V) (i j : V) (hd : 3 ≤ D) :
    PC3Derivable (color3System G) D ((X i-X j)^3-(X i-X j)) := by
  have eq : ((X i-X j)^3-(X i-X j) : P V) = (X i^3-X i)-(X j^3-X j) := by
    linear_combination (-X i * X j * (X i - X j)) * (three (V:=V))
  rw [eq]; exact minus (fieldD G i hd) (fieldD G j hd)

end Research209
end
end

-- source Column209
section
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
end

-- source Moments209
section

/-! Moment extension and the dual of strict, dynamic polynomial calculus. -/
open MvPolynomial PEqualNP.ProofComplexity
noncomputable section
namespace Research209
variable {V : Type}
abbrev Test (V : Type) := P V →ₗ[K] K

def space (F : Set (P V)) (D : ℕ) : Submodule K (P V) where
  carrier := {p | PC3Derivable F D p}
  zero_mem' := .zero
  add_mem' ha hb := PC3Derivable.add ha hb
  smul_mem' c _ ha := PC3Derivable.smul c ha

def cut (V : Type) (d : ℕ) : Submodule K (P V) where
  carrier := {p | p.totalDegree ≤ d}
  zero_mem' := by simp
  add_mem' {a b} ha hb := (totalDegree_add a b).trans (max_le ha hb)
  smul_mem' c a ha := (totalDegree_smul_le c a).trans ha

def Kills (F : Set (P V)) (D : ℕ) (L : Test V) :=
  ∀ p, PC3Derivable F D p → L p = 0

/-- Finite or infinite ambient space. The input functional is only used on U.
    Separate one nonzero value, then recover every other value by linearity. -/
theorem glue (E U : Submodule K (P V)) (L : Test V) :
    (∃ T : Test V, (∀ p ∈ E, T p = 0) ∧ (∀ p ∈ U, T p = L p)) ↔
    (∀ p ∈ E, p ∈ U → L p = 0) := by
  constructor
  · rintro ⟨T,h,g⟩ p hp hu; rw [← g p hu]; exact h p hp
  intro h
  by_cases z : ∀ p ∈ U, L p = 0
  · exact ⟨0,fun _ _ => rfl,fun p hp => (z p hp).symm⟩
  push Not at z
  obtain ⟨a,ha,na⟩ := z
  let W := E ⊔ (U ⊓ LinearMap.ker L)
  have out : a ∉ W := by
    intro hw
    obtain ⟨e,he,u,hu,rfl⟩ := Submodule.mem_sup.mp hw
    have hU : e ∈ U := by simpa using U.sub_mem ha hu.1
    apply na
    rw [map_add, h e he hU, (show L u = 0 from hu.2), zero_add]
  obtain ⟨T,ht,ta⟩ := LinearMap.exists_extend_of_notMem (K := K) (V := P V) (p := W) (v := a) (0 : W →ₗ[K] K) out (L a)
  have vanish (p) (hp : p ∈ W) : T p = 0 := DFunLike.congr_fun ht ⟨p,hp⟩
  refine ⟨T,fun p hp => vanish p (Submodule.mem_sup_left hp),?_⟩
  intro p hp
  have hw : (L a) • p - (L p) • a ∈ W :=
    Submodule.mem_sup_right ⟨U.sub_mem (U.smul_mem _ hp) (U.smul_mem _ ha), by
      change L ((L a) • p - (L p) • a) = 0
      rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]⟩
  have e := vanish _ hw
  rw [map_sub,map_smul,map_smul,ta,smul_eq_mul,smul_eq_mul,sub_eq_zero] at e
  exact mul_left_cancel₀ na (e.trans (mul_comm _ _))

/-- Exact obstruction to extending prescribed moments through order d into a
    test vanishing on every row of a strict degree-D derivation. -/
theorem extension_iff (F : Set (P V)) (D d : ℕ) (L : Test V) :
    (∃ T : Test V, Kills F D T ∧ ∀ p, p.totalDegree ≤ d → T p = L p) ↔
    (∀ p, PC3Derivable F D p → p.totalDegree ≤ d → L p = 0) :=
  glue (space F D) (cut V d) L

theorem all_extend_iff (F : Set (P V)) (D d : ℕ) :
    (∀ L : Test V, Kills F d L →
      ∃ T : Test V, Kills F D T ∧ ∀ p, p.totalDegree ≤ d → T p = L p) ↔
    (∀ p, PC3Derivable F D p → p.totalDegree ≤ d → PC3Derivable F d p) := by
  constructor
  · intro ext p hp hd
    by_contra h
    obtain ⟨L,ne,van⟩ := Submodule.exists_le_ker_of_notMem (K := K) (V := P V) (p := space F d) (v := p) (show p ∉ space F d from h)
    exact ne ((extension_iff F D d L).mp (ext L (fun _ hx => van hx)) p hp hd)
  · intro c L h; exact (extension_iff F D d L).mpr fun p hp hd => h p (c p hp hd)

def Stable (F : Set (P V)) (D : ℕ) (A : Set (Test V)) : Prop :=
  (∀ L ∈ A, ∀ p ∈ F, p.totalDegree ≤ D → L p = 0) ∧
  (∀ L ∈ A, ∀ i : V, ∃ M ∈ A, ∀ p : P V, p.totalDegree < D → M p = L (X i * p))

theorem largestStable (F : Set (P V)) (D : ℕ) : Stable F D {L | Kills F D L} := by
  refine ⟨fun _ h p hp hd => h p (.ax hp hd), ?_⟩
  intro L h i
  by_cases hD : D = 0
  · exact ⟨L,h,fun _ hd => by omega⟩
  let A : Test V := L.comp (LinearMap.mulLeft K (X i))
  obtain ⟨M,u,v⟩ := (extension_iff F D (D-1) A).mpr (by
    intro p hp hd
    exact h _ (hp.mulX i ((totalDegree_mul ..).trans (by rw [totalDegree_X]; omega))))
  exact ⟨M,u,fun p hp => v p (by omega)⟩

theorem stable_sound {F : Set (P V)} {D : ℕ} {A : Set (Test V)}
    (a : Stable F D A) {p : P V} (h : PC3Derivable F D p) : ∀ L ∈ A, L p = 0 := by
  induction h with
  | ax hp hd => exact fun L hL => a.1 L hL _ hp hd
  | zero => exact fun _ _ => map_zero _
  | add _ _ u v => intro L hL; rw [map_add,u L hL,v L hL,add_zero]
  | smul c _ u => intro L hL; rw [map_smul,u L hL,smul_zero]
  | @mulX i p _ bd ih =>
    intro L hL
    by_cases z : p = 0
    · simp [z]
    obtain ⟨M,hM,g⟩ := a.2 L hL i
    have t := deg_of_mulX i z
    rw [← g p (by omega)]
    exact ih M hM

theorem stable_iff (F : Set (P V)) (D : ℕ) :
    (¬ PC3Refutable F D) ↔
    ∃ A : Set (Test V), Stable F D A ∧ ∃ L ∈ A, L 1 = 1 := by
  constructor
  · intro hn
    obtain ⟨L,h,hl⟩ := LinearMap.exists_extend_of_notMem (K := K) (V := P V) (p := space F D) (v := (1 : P V)) (V' := K)
      (0 : (space F D) →ₗ[K] K) (show (1 : P V) ∉ space F D from hn) 1
    exact ⟨_,largestStable F D,L,fun p hp => DFunLike.congr_fun h ⟨p,hp⟩,hl⟩
  · rintro ⟨A,a,L,hL,u⟩ p
    exact one_ne_zero (u.symm.trans (stable_sound a p L hL))
end Research209
end
end

-- source Four209
section
/-! All odd base cycles with four layers. -/
open MvPolynomial PEqualNP.ProofComplexity
noncomputable section
namespace Research209.Column
variable {V : Type} {G : SimpleGraph V}
set_option maxHeartbeats 1700000

lemma oddVanish {k : ℕ} (odd : k%2=1) (s : ℕ → P V)
    (wrap : ∀ i, s (i+k) = s i) (step : ∀ i, D G (s i+s (i+1))) :
    ∀ i, D G (s i) := by
  intro i
  have walk (n : ℕ) : D G (if n%2=0 then s i-s (i+n) else s i+s (i+n)) := by
    induction n with
    | zero => simpa using (PC3Derivable.zero (F:=color3System G) (B:=6))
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

/-- The graph can have identifications and extra edges. Only the listed adjacencies are used. -/
theorem fourWalk {k : ℕ} (odd : k%2=1) (o : V) (v : Fin 4 → ℕ → V)
    (wrap : ∀ t i, v t (i+k) = v t i)
    (base : ∀ i, G.Adj (v 0 i) (v 0 (i+1)))
    (up : ∀ t u : Fin 4, t.val + 1 = u.val → ∀ i, G.Adj (v t i) (v u (i+1)))
    (down : ∀ t u : Fin 4, t.val = u.val + 1 → ∀ i, G.Adj (v t i) (v u (i+1)))
    (top : ∀ i, G.Adj (v 3 i) o) : PC3Refutable (color3System G) 6 := by
  let p (t : Fin 4) (i : ℕ) : P V := X (v t i) - X o
  have low (t i) : Low (p t i) := subdeg .. 
  have edge (t u : Fin 4) (i : ℕ) (a : G.Adj (v t i) (v u (i+1))) :
      D G (H (p t i - p u (i+1))) := by
    unfold p H
    rw [sub_sub_sub_cancel_right]
    exact edgeD G a (by decide)
  have endEdge (i) : D G (H (p 3 i)) := edgeD G (top i) (by decide)
  have field (t i) : D G (F (p t i)) := diffD G _ _ (by decide)
  let j := fun i => J (p 0 i) (p 1 i) (p 2 i) (p 3 i)
  have eq (i) : D G (j i+j (i+1)) :=
    opp (low 0 i) (low 1 i) (low 2 i) (low 3 i)
      (low 0 (i+1)) (low 1 (i+1)) (low 2 (i+1)) (low 3 (i+1))
      (edge 0 0 i (base i)) (edge 0 1 i (up 0 1 rfl i)) (edge 1 0 i (down 1 0 rfl i))
      (edge 1 2 i (up 1 2 rfl i)) (edge 2 1 i (down 2 1 rfl i))
      (edge 2 3 i (up 2 3 rfl i)) (edge 3 2 i (down 3 2 rfl i))
      (endEdge i) (endEdge (i+1)) (field 3 i)
  have hj := oddVanish odd j (by intro i; simp only [j,p,wrap]) eq
  have nz (i) : D G (H (p 0 i)) :=
    force (low 0 i) (low 1 i) (low 2 i) (low 3 i) (field 0 i) (field 1 i) (endEdge i) (hj i)
  have vanish := oddVanish odd (p 0) (by intro i; simp only [p,wrap]) (fun i =>
    alt (low 0 i) (low 0 (i+1)) (nz i) (nz (i+1)) (edge 0 0 i (base i))) 0
  have sq := times vanish (p 0 0) ((Nat.add_le_add (low 0 0) (low 0 0)).trans (by decide))
  have h := minus sq (nz 0)
  rw [show p 0 0 * p 0 0 - H (p 0 0) = 1 by unfold H; ring] at h
  exact h

theorem gm4 (k : ℕ) (hk : 3 ≤ k) (odd : k%2=1) :
    PC3Refutable (color3System (genMycielski k 4)) 6 := by
  have pos : 0 < k := by omega
  have bound (t : Fin 4) (i : ℕ) : t.val*k+i%k < 4*k := by
    have a := Nat.mul_le_mul_right k (show t.val+1 ≤ 4 by omega)
    rw [Nat.add_mul,one_mul] at a
    have := Nat.mod_lt i pos; omega
  let v (t : Fin 4) (i : ℕ) : Fin (4*k+1) := ⟨t.val*k+i%k, Nat.lt_succ_of_lt (bound t i)⟩
  let o : Fin (4*k+1) := ⟨4*k,by omega⟩
  have div (t i) : (v t i).val/k = t.val := by
    dsimp [v]; rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt (Nat.mod_lt i pos),zero_add]
  have rem (t i) : (v t i).val%k = i%k := by simp [v]
  have cyc (i) : cycleAdj k (i%k) ((i+1)%k) := Or.inl (Nat.mod_add_mod ..)
  have next (i) : i%k ≠ (i+1)%k := by
    intro h
    have := Nat.mod_lt i pos
    have a : (i%k+1)%k=i%k := (Nat.mod_add_mod ..).trans h.symm
    by_cases q : i%k+1<k
    · rw [Nat.mod_eq_of_lt q] at a;omega
    · rw [show i%k+1=k by omega,Nat.mod_self] at a;omega
  have neq (t u i) : v t i ≠ v u (i+1) := by
    intro h
    exact next i ((rem t i).symm.trans ((congrArg (fun m => m.val%k) h).trans (rem u (i+1))))
  have cross (t u : Fin 4) (h : t.val+1=u.val ∨ u.val+1=t.val) (i) :
      (genMycielski k 4).Adj (v t i) (v u (i+1)) :=
    ⟨neq t u i, Or.inr (Or.inl ⟨bound t i,bound u (i+1),by rw [div,div]; exact h,
      by rw [rem,rem];exact cyc i⟩)⟩
  apply fourWalk odd o v
  · intro t i; simp [v]
  · intro i
    refine ⟨neq 0 0 i,Or.inl ?_⟩
    simpa [v] using And.intro (Nat.mod_lt i pos) (And.intro (Nat.mod_lt (i+1) pos) (cyc i))
  · exact fun t u h => cross t u (.inl h)
  · exact fun t u h => cross t u (.inr h.symm)
  · intro i
    have b : (v 3 i).val < 4*k := bound 3 i
    exact ⟨fun h => (ne_of_lt b) (congrArg Fin.val h),
      Or.inr (Or.inr (Or.inr ⟨rfl,b,by rw [div];rfl⟩))⟩

theorem gm94 : PC3Refutable (color3System (genMycielski 9 4)) 6 :=
  gm4 9 (by decide) (by decide)

end Research209.Column
end
end

-- source Pin209
section

/-! Removing two adjacent pins. A pair of affine substitutions replaces
homogeneous-component bookkeeping. Only the current predecessor is shifted. -/
open MvPolynomial PEqualNP.ProofComplexity
noncomputable section
namespace Research209.Pin
variable {V : Type} (a b : V) (α β : K)

def z : P V := X b-X a
def side (i : V) : P V := C (β-α) * (X i-X a)
def pos (i : V) : P V := C α + side a α β i
def neg (i : V) : P V := C α - side a α β i
def T (p : P V) := (1+z a b)*aeval (pos a α β) p + (1-z a b)*aeval (neg a α β) p
def U (p : P V) := (1+z a b)*aeval (pos a α β) p - (1-z a b)*aeval (neg a α β) p

lemma sd (i : V) : (side a α β i).totalDegree ≤ 1 :=
  (totalDegree_mul ..).trans (by rw [totalDegree_C,zero_add]; exact subdeg ..)
lemma pd (i : V) : (pos a α β i).totalDegree ≤ 1 :=
  (totalDegree_add ..).trans (max_le (by simp) (sd ..))
lemma nd (i : V) : (neg a α β i).totalDegree ≤ 1 :=
  (totalDegree_sub ..).trans (max_le (by simp) (sd ..))

lemma degT (p : P V) : (T a b α β p).totalDegree ≤ p.totalDegree+1 := by
  have h₁ : (1+z a b).totalDegree ≤ 1 :=
    (totalDegree_add ..).trans (max_le (by simp) (subdeg b a))
  have h₂ : (1-z a b).totalDegree ≤ 1 :=
    (totalDegree_sub ..).trans (max_le (by simp) (subdeg b a))
  rw [Nat.add_comm]
  exact (totalDegree_add ..).trans (max_le
    ((totalDegree_mul ..).trans (Nat.add_le_add h₁ (affineDeg _ (pd a α β) p)))
    ((totalDegree_mul ..).trans (Nat.add_le_add h₂ (affineDeg _ (nd a α β) p))))

lemma mo (i : V) (p : P V) :
    T a b α β (X i*p) = C α * T a b α β p + side a α β i * U a b α β p := by
  unfold T U; rw [map_mul,map_mul,aeval_X,aeval_X]; unfold pos neg; ring

lemma flip (p : P V) :
    U a b α β p = z a b * T a b α β p -
      (aeval (pos a α β) p - aeval (neg a α β) p)*(z a b^2-1) := by
  unfold U T; ring

lemma cube (u : K) : (C u : P V)^3 = C u := by
  rw [← map_pow, (show ∀ t : K, t^3 = t by decide) u]

lemma cubeSum (x y : P V) : (x+y)^3 = x^3+y^3 := by
  linear_combination (x*y*(x+y))*(three (V:=V))

lemma fieldMap (i : V) :
    T a b α β (X i^3-X i) =
      z a b * (C (β-α)*((X i-X a)^3-(X i-X a))) +
      z a b * (C (β-α)*((X i-X a)^3-(X i-X a))) := by
  unfold T
  simp only [map_sub,map_pow,aeval_X,pos,neg,side]
  let t : P V := (C β - C α) * (X i - X a)
  have c1 : (C α - t)^3 = (C α)^3 - t^3 := by
    rw [sub_eq_add_neg,cubeSum]; ring
  have c2 : (C β-C α : P V)^3 = C β-C α := by rw [← map_sub,cube]
  rw [cubeSum (C α) t,c1]
  unfold t
  rw [mul_pow,c2,cube]
  ring

lemma edgeMap (ne : α ≠ β) (i j : V) :
    T a b α β ((X i-X j)^2-1) = ((X i-X j)^2-1)+((X i-X j)^2-1) := by
  have e : (C (β-α) : P V)^2 = 1 := by
    rw [← map_pow,(show ∀ s t : K, s ≠ t → (t-s)^2 = 1 by decide) α β ne,map_one]
  unfold T
  simp only [map_sub,map_pow,aeval_X,map_one]
  have p : pos a α β i-pos a α β j = C (β-α)*(X i-X j) := by unfold pos side; ring
  have n : neg a α β i-neg a α β j = -(C (β-α)*(X i-X j)) := by unfold neg side; ring
  rw [p,n,neg_sq,mul_pow,e]; ring

lemma pinA : T a b α β (X a-C α) = 0 := by
  simp [T,pos,neg,side]

lemma pinB : T a b α β (X b-C β) = C (β-α)*(z a b^2-1)+C (β-α)*(z a b^2-1) := by
  simp only [T,map_sub,aeval_X,aeval_C,pos,neg,side,z]
  rw [show algebraMap K (P V) β = C β by rfl]; ring

variable {G : SimpleGraph V} {D : ℕ}
def pinned (G : SimpleGraph V) := color3System G ∪ {X a-C α, X b-C β}

lemma transform (e : G.Adj a b) (ne : α ≠ β) {p : P V}
    (h : PC3Derivable (pinned a b α β G) D p) :
    PC3Derivable (color3System G) (D+1) (T a b α β p) := by
  induction h with
  | @ax p hp bd =>
    rcases hp with (⟨i,rfl⟩ | ⟨i,j,ij,rfl⟩) | (rfl | h)
    · have t := totalDegree_add (X i^3-X i : P V) (X i)
      rw [sub_add_cancel,totalDegree_X_pow,totalDegree_X] at t
      have lo : 3 ≤ D := by omega
      have q := cmul (β-α) (diffD G i a (show 3 ≤ D+1 by omega))
      have s : ((X i-X a)^3-(X i-X a) : P V).totalDegree ≤ 3 :=
        (totalDegree_sub ..).trans (max_le ((totalDegree_pow ..).trans
          (by have := subdeg i a; omega)) ((subdeg i a).trans (by decide)))
      have w := times q (z a b) (by
        have h1 : (z a b).totalDegree ≤ 1 := subdeg b a
        have h2 : (C (β-α)*((X i-X a)^3-(X i-X a)) : P V).totalDegree ≤ 3 :=
          (totalDegree_mul ..).trans (by rw [totalDegree_C,zero_add]; exact s)
        omega)
      rw [fieldMap]; exact w.add w
    · rw [edgeMap a b α β ne]
      have u : PC3Derivable (color3System G) (D+1) ((X i-X j)^2-1) :=
        .ax (Or.inr ⟨i,j,ij,rfl⟩) (by omega)
      exact u.add u
    · rw [pinA]; exact .zero
    · change p = X b-C β at h; subst p
      have t := totalDegree_add (X b-C β : P V) (C β)
      rw [sub_add_cancel,totalDegree_X,totalDegree_C] at t
      have w := cmul (β-α) (edgeD G e.symm (show 2 ≤ D+1 by omega))
      rw [pinB]; exact w.add w
  | zero => simp only [T,map_zero,mul_zero,add_zero]; exact .zero
  | @add p q _ _ hp hq =>
    rw [show T a b α β (p+q) = T a b α β p + T a b α β q by
      unfold T; rw [map_add,map_add];ring]
    exact hp.add hq
  | @smul c p _ ih =>
    rw [show T a b α β (c • p) = c • T a b α β p by
      simp only [T,map_smul,mul_smul_comm,smul_add]]
    exact ih.smul c
  | @mulX i p _ bd ih =>
    by_cases h0 : p = 0
    · simp only [h0,mul_zero] at ih ⊢; exact ih
    have lt := deg_of_mulX i h0
    have z1 : (z a b).totalDegree ≤ 1 := subdeg b a
    have hq : PC3Derivable (color3System G) (D+1) (U a b α β p) := by
      rw [flip]
      apply minus
      · exact times ih _ (by have := degT a b α β p; omega)
      · apply times (edgeD G e.symm (show 2 ≤ D+1 by omega))
        have s : (aeval (pos a α β) p - aeval (neg a α β) p).totalDegree ≤ p.totalDegree :=
          (totalDegree_sub ..).trans (max_le (affineDeg _ (pd a α β) _) (affineDeg _ (nd a α β) _))
        have t : (z a b^2-1).totalDegree ≤ 2 :=
          (totalDegree_sub ..).trans (max_le ((totalDegree_pow ..).trans (by omega)) (by simp))
        change (aeval (pos a α β) p - aeval (neg a α β) p).totalDegree + (z a b^2-1).totalDegree ≤ D+1
        omega
    have du : (U a b α β p).totalDegree ≤ 1+p.totalDegree :=
      (totalDegree_sub ..).trans (max_le
        ((totalDegree_mul ..).trans (Nat.add_le_add
          ((totalDegree_add ..).trans (max_le (by simp) z1)) (affineDeg _ (pd a α β) p)))
        ((totalDegree_mul ..).trans (Nat.add_le_add
          ((totalDegree_sub ..).trans (max_le (by simp) z1)) (affineDeg _ (nd a α β) p))))
    rw [mo]; exact (cmul α ih).add (times hq _ (by have := sd a α β i; omega))

end Research209.Pin
open Research209 Research209.Pin
theorem PEqualNP.Outside.L_pcx_762 :
    ∀ (V : Type) (G : SimpleGraph V) (a b : V) (α β : ZMod 3) (D : ℕ), G.Adj a b → α ≠ β →
      PC3Refutable (color3System G ∪ {X a-C α,X b-C β}) D →
      PC3Refutable (color3System G) (D+1) := by
  intro V G a b α β D e ne h
  have w := transform a b α β e ne h
  rw [show T a b α β 1 = 1+1 by unfold T; rw [map_one,map_one];ring] at w
  have r := w.add w
  rw [show (1+1 : P V)+(1+1) = 1 by linear_combination (three (V:=V))] at r
  exact r
end
end

-- source Bridge209
section

open MvPolynomial PEqualNP.ProofComplexity
noncomputable section
namespace Research209

/-- There is no unconditional all-order extension theorem even in the
    four-layer family. This uses neither the large matrix nor a SAT solver. -/
theorem failsFourToSix (k : ℕ) (hk : 7 ≤ k) (odd : k%2=1) :
    let F := color3System (genMycielski k 4)
    ∃ L : Test (Fin (4*k+1)), Kills F 4 L ∧ L 1 = 1 ∧
      ¬ ∃ T : Test (Fin (4*k+1)), Kills F 6 T ∧ ∀ p, p.totalDegree ≤ 4 → T p = L p := by
  dsimp only
  obtain ⟨_,st,L,hL,norm⟩ := (stable_iff _ _).mp
    (Section208.layered k 4 hk odd (by decide)).2
  refine ⟨L,fun _ hp => stable_sound st hp L hL,norm,?_⟩
  rintro ⟨T,kill,agree⟩
  have q := kill 1 (Column.gm4 k (by omega) odd)
  rw [agree 1 (by simp),norm] at q
  exact one_ne_zero q

theorem collapse {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (φ : V → W) (pres : ∀ i j, G.Adj i j → H.Adj (φ i) (φ j))
    {d : ℕ} {p : P V} (h : PC3Derivable (color3System G) d p) :
    PC3Derivable (color3System H) d (rename φ p) := by
  induction h with
  | @ax p hp hd =>
    refine .ax ?_ ((totalDegree_rename_le φ p).trans hd)
    rcases hp with ⟨i,rfl⟩|⟨i,j,e,rfl⟩
    · exact Or.inl ⟨φ i, by rw [map_sub,map_pow,rename_X]⟩
    · exact Or.inr ⟨_,_,pres i j e, by simp only [map_sub,map_pow,rename_X,map_one]⟩
  | zero => rw [map_zero]; exact .zero
  | add _ _ h g => rw [map_add]; exact h.add g
  | smul c _ h => rw [map_smul]; exact h.smul c
  | @mulX i p _ hd ih =>
    have t := (totalDegree_rename_le φ (X i*p)).trans hd
    rw [map_mul,rename_X] at t ⊢
    exact ih.mulX _ t

/-- If a finite certificate rules out degree five, precoloring any adjacent
    pair cannot lower the minimum below five. -/
theorem pinned94
    (lower : ¬ PC3Refutable (color3System (genMycielski 9 4)) 5)
    (a b : Fin (4*9+1)) (α β : K) (e : (genMycielski 9 4).Adj a b) (ne : α ≠ β) :
    ¬ PC3Refutable (color3System (genMycielski 9 4) ∪ {X a-C α,X b-C β}) 4 :=
  fun h => lower (PEqualNP.Outside.L_pcx_762 _ _ a b α β 4 e ne h)
end Research209
end
end

-- source Transfer209
section
open MvPolynomial PEqualNP.ProofComplexity
namespace Research209
private def col (i : ℕ) := if i < 9 then i else (i-9)%2
private lemma cb (i : ℕ) : col i < 9 := by unfold col; split <;> omega
private lemma step9 {k i : ℕ} (hk : 9 ≤ k) (odd : k%2=1) (hi : i<k) :
    cycleAdj 9 (col i) (col ((i+1)%k)) := by
  by_cases h : i+1<k
  · rw [Nat.mod_eq_of_lt h]
    unfold cycleAdj col
    split_ifs <;> omega
  · rw [show i+1=k by omega,Nat.mod_self]
    by_cases small : i < 9
    · rw [show i = 8 by omega]; exact Or.inl (by decide)
    · unfold cycleAdj col; split_ifs <;> omega

private lemma fold9 {k i j : ℕ} (hk : 9 ≤ k) (odd : k%2=1) (hi : i<k) (hj : j<k)
    (e : cycleAdj k i j) : cycleAdj 9 (col i) (col j) := by
  rcases e with h|h
  · rw [← h];exact step9 hk odd hi
  · rw [← h];exact Or.symm (step9 hk odd hj)

set_option maxHeartbeats 1500000
theorem map94 (k r : ℕ) (hk : 9 ≤ k) (odd : k%2=1) (hr : 4 ≤ r) :
    ∃ φ : Fin (r*k+1) → Fin (4*9+1), ∀ u v, (genMycielski k r).Adj u v →
       (genMycielski 9 4).Adj (φ u) (φ v) := by
  have pos : 0 < k := by omega
  let ht (u : Fin (r*k+1)) := u.val/k+4-r
  have hb (u : Fin (r*k+1)) (h : u.val<r*k) : ht u < 4 := by
    have := (Nat.div_lt_iff_lt_mul pos).mpr h
    unfold ht; omega
  let num (u : Fin (r*k+1)) := if u.val < r*k then 9*ht u+col (u.val%k) else 36
  let φ (u : Fin (r*k+1)) : Fin (4*9+1) := ⟨num u, by
    unfold num
    split
    · rename_i p; have := hb u p;have := cb (u.val%k); omega
    · decide⟩
  have bot (u : Fin (r*k+1)) (h : u.val < r*k) : (φ u).val < 36 ∧ (φ u).val/9 = ht u ∧
      (φ u).val%9 = col (u.val%k) := by
    change num u < 36 ∧ num u/9 = ht u ∧ num u%9 = col (u.val%k)
    rw [show num u = 9*ht u+col (u.val%k) from ite_eq_left h]
    have := hb u h;have := cb (u.val%k);omega
  have ap (u : Fin (r*k+1)) (h : u.val=r*k) : (φ u).val=36 := by
    change num u = 36;unfold num;rw [h,ite_eq_right (by omega)]
  have grid (u v : Fin (r*k+1)) (hu : u.val<r*k) (hv : v.val<r*k)
      (c : cycleAdj k (u.val%k) (v.val%k))
      (pair : (ht u = 0 ∧ ht v = 0) ∨ ht u+1 = ht v ∨ ht v+1 = ht u) :
      (genMycielski 9 4).Adj (φ u) (φ v) := by
    obtain ⟨p,q,s⟩ := bot u hu
    obtain ⟨x,y,z⟩ := bot v hv
    have a := fold9 hk odd (Nat.mod_lt _ pos) (Nat.mod_lt _ pos) c
    rw [← s,← z] at a
    refine ⟨?_,?_⟩
    · intro eq; rw [eq] at a; unfold cycleAdj at a; omega
    rcases pair with h|h
    · have m : (φ u).val < 9 := by omega
      have n : (φ v).val < 9 := by omega
      rw [Nat.mod_eq_of_lt m,Nat.mod_eq_of_lt n] at a
      exact Or.inl ⟨m,n,a⟩
    · exact Or.inr (Or.inl ⟨p,x,by rw [q,y];exact h,a⟩)
  have spoke (u v : Fin (r*k+1)) (h : u.val=r*k) (v1 : v.val<r*k)
      (v2 : v.val/k+1=r) : (genMycielski 9 4).Adj (φ u) (φ v) := by
    have a := ap u h
    obtain ⟨b,c,_⟩ := bot v v1
    refine ⟨fun h => (ne_of_lt b) ((congrArg Fin.val h).symm.trans a),
      Or.inr (Or.inr (Or.inl ⟨a,b,?_⟩))⟩
    rw [c];unfold ht;omega
  refine ⟨φ,?_⟩
  rintro u v ⟨_,h⟩
  rcases h with ⟨p,q,t⟩|⟨p,q,s,t⟩|⟨p,q,t⟩|⟨p,q,t⟩
  · have a := Nat.mul_le_mul_right k (show 1≤r by omega)
    rw [one_mul] at a
    apply grid u v (by omega) (by omega)
    · rw [Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt q];exact t
    · unfold ht;rw [Nat.div_eq_of_lt p,Nat.div_eq_of_lt q];omega
  · exact grid u v p q t (by unfold ht;omega)
  · exact spoke u v p q t
  · exact (spoke v u p q t).symm

/-- The only input left to a finite external checker is named explicitly. -/
theorem six_family (lower : ¬ PC3Refutable (color3System (genMycielski 9 4)) 5)
    (k r : ℕ) (hk : 9 ≤ k) (odd : k%2=1) (hr : 4 ≤ r) :
    ¬ PC3Refutable (color3System (genMycielski k r)) 5 := by
  obtain ⟨φ,h⟩ := map94 k r hk odd hr
  intro ref
  have m := collapse _ _ φ h ref
  rw [map_one] at m
  exact lower m

theorem exactFour (lower : ¬ PC3Refutable (color3System (genMycielski 9 4)) 5)
    (k : ℕ) (hk : 9 ≤ k) (odd : k%2=1) :
    PC3Refutable (color3System (genMycielski k 4)) 6 ∧
    ¬ PC3Refutable (color3System (genMycielski k 4)) 5 :=
  ⟨Column.gm4 _ (by omega) odd, six_family lower k 4 hk odd (by decide)⟩
end Research209
end

-- source Audit209
section
/-! Direct re-import in a fresh process. The last two large-instance results
    retain the degree-five non-refutation as a visible hypothesis. -/
open PEqualNP.ProofComplexity

#check Research209.extension_iff
#check Research209.all_extend_iff
#check Research209.stable_iff
#check Research209.failsFourToSix
#check Research209.Column.gm4
#check Research209.exactFour
#check Research209.six_family
#check Research209.pinned94
#check PEqualNP.Outside.L_pcx_762

#print axioms Research209.extension_iff
#print axioms Research209.all_extend_iff
#print axioms Research209.largestStable
#print axioms Research209.stable_iff
#print axioms Research209.failsFourToSix
#print axioms Research209.Column.cubic
#print axioms Research209.Column.force
#print axioms Research209.Column.fourWalk
#print axioms Research209.Column.gm4
#print axioms Research209.Column.gm94
#print axioms Research209.Pin.transform
#print axioms PEqualNP.Outside.L_pcx_762
#print axioms Research209.collapse
#print axioms Research209.map94
#print axioms Research209.pinned94
#print axioms Research209.exactFour
#print axioms Research209.six_family

-- Original formal_statement, checked verbatim as a type.
example : ∀ (V : Type) (G : SimpleGraph V) (a b : V) (α β : ZMod 3) (D : ℕ), G.Adj a b → α ≠ β →
  PEqualNP.ProofComplexity.PC3Refutable (PEqualNP.ProofComplexity.color3System G ∪ {MvPolynomial.X a - MvPolynomial.C α, MvPolynomial.X b - MvPolynomial.C β}) D →
  PEqualNP.ProofComplexity.PC3Refutable (PEqualNP.ProofComplexity.color3System G) (D + 1) :=
  PEqualNP.Outside.L_pcx_762
end

-- source Walk210
section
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
end

-- source Cubic210
section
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
end

-- source Five210
section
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
end

-- source Move210
section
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
end

-- source Layers210
section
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
end

-- source Grid210
section
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column
noncomputable section
namespace Sect210.Grid
inductive I where
  | a | b | c | d | e
  deriving DecidableEq, Repr
open I
abbrev MS := Multiset I
abbrev M := MS → K

def j (m : M) (s : MS) := m (c ::ₘ c ::ₘ e ::ₘ s) + m (b ::ₘ d ::ₘ d ::ₘ s)
    - m (a ::ₘ c ::ₘ c ::ₘ s) - m (b ::ₘ b ::ₘ d ::ₘ s) + m (a ::ₘ a ::ₘ c ::ₘ s)
    + m (a ::ₘ b ::ₘ b ::ₘ s) - m (a ::ₘ a ::ₘ b ::ₘ s) - m (e ::ₘ s) - m (c ::ₘ s)

structure Ok (m : M) (n : ℕ) : Prop where
  field : ∀ i s, Multiset.card s ≤ n → m (i ::ₘ i ::ₘ i ::ₘ s) = m (i ::ₘ s)
  top : ∀ s, Multiset.card s ≤ n+1 → m (e ::ₘ e ::ₘ s) = m s
  cubic : ∀ s, Multiset.card s ≤ n → j m s = 0

def step (m : M) (i : I) : M := fun s => m (i ::ₘ s)

lemma lower {m : M} (h : Ok m 3) (i : I) : Ok (step m i) 2 := by
  constructor
  · intro x s hs
    unfold step
    rw [Multiset.cons_swap i x, Multiset.cons_swap i x, Multiset.cons_swap i x]
    exact (h.field x (i ::ₘ s) (by simp;omega))
  · intro s hs
    unfold step
    rw [Multiset.cons_swap i e, Multiset.cons_swap i e]
    exact h.top _ (by simp; omega)
  · intro s hs
    have g (x y z : I) : step m i (x ::ₘ y ::ₘ z ::ₘ s) = m (x ::ₘ y ::ₘ z ::ₘ i ::ₘ s) := by
      unfold step
      exact congrArg m ((Multiset.cons_swap i x _).trans
        (congrArg (Multiset.cons x) ((Multiset.cons_swap i y _).trans
         (congrArg (Multiset.cons y) (Multiset.cons_swap i z s)))))
    have v (x : I) : step m i (x ::ₘ s) = m (x ::ₘ i ::ₘ s) := congrArg m (Multiset.cons_swap ..)
    unfold j; simp only [g,v]
    exact h.cubic _ (by simp;omega)

def value (m : M) : Test I :=
  (Finsupp.linearCombination K (fun s : I →₀ ℕ => m s.toMultiset)).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

lemma onMono (m : M) (s : I →₀ ℕ) (z : K) :
    value m (monomial s z) = z * m s.toMultiset := by
  change Finsupp.linearCombination K (fun u : I →₀ ℕ => m u.toMultiset)
    (Finsupp.single s z) = _
  rw [Finsupp.linearCombination_single];rfl

lemma join (i : I) (s : I →₀ ℕ) (z : K) :
    (X i : P I) * monomial s z = monomial (Finsupp.single i 1 + s) z := by
  rw [monomial_single_add,pow_one]

lemma valueOne (m : M) : value m 1 = m 0 := by
  rw [MvPolynomial.one_def,onMono,Finsupp.toMultiset_zero,one_mul]
lemma valueX (m : M) (i : I) (p : P I) :
    value m (X i*p) = value (step m i) p := by
  rw [p.as_sum,Finset.mul_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [join,onMono,onMono]
  simp only [Finsupp.toMultiset_add,Finsupp.toMultiset_single,one_nsmul]
  rfl

lemma agree {m u : M} (g : ∀ s, Multiset.card s ≤ 5 → u s = m s)
    (p : P I) (hp : p.totalDegree < 6) : value u p = value m p := by
  rw [p.as_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [onMono,onMono,g]
  rw [Finsupp.card_toMultiset]; exact (le_totalDegree hs).trans (by omega)

def colJ : P I := J5 (X a) (X b) (X c) (X d) (X e)
def localSystem : Set (P I) :=
  {p | (∃ i, p=F (X i)) ∨ p=H (X e) ∨ p=colJ}

lemma valueVar (m : M) (i : I) : value m (X i) = m (i ::ₘ 0) := by
  simpa only [mul_one,step,valueOne] using valueX m i 1

lemma valueJ (m : M) : value m colJ = j m 0 := by
  rw [show colJ =
    X c*(X c*X e)+X b*(X d*X d)-X a*(X c*X c)-X b*(X b*X d)
      +X a*(X a*X c)+X a*(X b*X b)-X a*(X a*X b)-X e-X c by
        unfold colJ J5 R5 T Q;ring]
  simp only [map_add,map_sub,valueX,valueVar,j,step]


lemma valueH (m : M) (i : I) : value m (H (X i)) = m (i ::ₘ i ::ₘ 0)-m 0 := by
  simp only [H,pow_two,map_sub,valueX,valueVar,valueOne,step]

lemma killsInput {m : M} (h : Ok m 3) (p) (hp : p ∈ localSystem) : value m p=0 := by
  rcases hp with ⟨i,rfl⟩|rfl|rfl
  · rw [show F (X i : P I)=X i*(X i*X i)-X i by unfold F;ring]
    simp only [map_sub,valueX,valueVar,step]
    exact sub_eq_zero.mpr (h.field _ _ (by simp))
  · rw [valueH];exact sub_eq_zero.mpr (h.top _ (by simp))
  · rw [valueJ];exact h.cubic _ (by simp)

theorem localUpper : PC3Derivable localSystem 7 (H (X b)) := by
  have l (i : I) : Low (X i : P I) := by unfold Low; simp
  have fl (i : I) : Dv localSystem 7 (F (X i)) :=
    .ax (Or.inl ⟨i,rfl⟩) ((ff (l i)).trans (by decide))
  apply force5 (l a) (l b) (l c) (l d) (l e) (fl _) (fl _) (fl _)
  · exact .ax (Or.inr (Or.inl rfl)) ((hh (l e)).trans (by decide))
  · have dt : (T (X a) (X c) (X e) : P I).totalDegree ≤ 3 :=
      db (dp (dp ((l c).trans (by decide)) (dm (qq (l c)) (l e))) (dm (ds (l c)) (l a))) (dm (l c) (ds (l a)))
    have dr : (R5 (X a) (X b) (X d) : P I).totalDegree ≤ 2 :=
      db (dp (db (ds (l d)) (dm (l b) (l d))) (dm (l a) (l b))) (ds (l a))
    exact .ax (Or.inr (Or.inr rfl)) ((db (dm (l b) dr) dt).trans (by decide))

end Sect210.Grid
end
end

-- source Seed210
section
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column
noncomputable section
namespace Sect210.Grid
open I
def seed (s : MS) : K :=
  if s.count a + s.count b + s.count d = 0 ∧ s.card % 2 = 0 then
    (if s.count c = 0 then 1 else if s.count c % 2 = 1 then -1 else 0)
  else 0

lemma seedOk : Ok seed 2 := by
  constructor
  · intro i s _
    have par (n : ℕ) : (n+1+1)%2=n%2 := by omega
    cases i <;> simp [seed,par]
  · intro s _
    have par (n : ℕ) : (n+1+1)%2=n%2 := by omega
    simp [seed,par]
  · intro s hs
    rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega) with h|h|h
    · rw [Multiset.card_eq_zero.mp h];decide
    · obtain ⟨x,rfl⟩ := Multiset.card_eq_one.mp h
      cases x <;> decide
    · obtain ⟨x,y,rfl⟩ := Multiset.card_eq_two.mp h
      cases x <;> cases y <;> decide
end Sect210.Grid
end
end

-- source Correction210
section
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column
noncomputable section
namespace Sect210.Grid
open I
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

/-- Negative inverse of the pairing on normal cubics. All 26 equations are checked below. -/
def row (m : M) (i : ℕ) : K :=
  if i = 156 then (j m (a ::ₘ a ::ₘ b ::ₘ 0) - j m (a ::ₘ a ::ₘ c ::ₘ 0) - j m (a ::ₘ b ::ₘ b ::ₘ 0) + j m (a ::ₘ c ::ₘ c ::ₘ 0) + j m (b ::ₘ b ::ₘ d ::ₘ 0) - j m (b ::ₘ c ::ₘ c ::ₘ 0) - j m (b ::ₘ c ::ₘ d ::ₘ 0) + j m (b ::ₘ d ::ₘ d ::ₘ 0) - j m (c ::ₘ c ::ₘ d ::ₘ 0) + j m (c ::ₘ c ::ₘ e ::ₘ 0)) else
  if i = 150 then (-j m (a ::ₘ a ::ₘ b ::ₘ 0) + j m (a ::ₘ a ::ₘ c ::ₘ 0) + j m (a ::ₘ b ::ₘ b ::ₘ 0) - j m (a ::ₘ c ::ₘ c ::ₘ 0) - j m (b ::ₘ b ::ₘ c ::ₘ 0) + j m (b ::ₘ b ::ₘ d ::ₘ 0) - j m (b ::ₘ b ::ₘ e ::ₘ 0) - j m (b ::ₘ c ::ₘ e ::ₘ 0) - j m (b ::ₘ d ::ₘ d ::ₘ 0) + j m (c ::ₘ c ::ₘ e ::ₘ 0)) else
  if i = 132 then (-j m (b ::ₘ b ::ₘ c ::ₘ 0) - j m (b ::ₘ b ::ₘ d ::ₘ 0) - j m (b ::ₘ c ::ₘ c ::ₘ 0) - j m (b ::ₘ c ::ₘ d ::ₘ 0) - j m (c ::ₘ c ::ₘ d ::ₘ 0)) else
  if i = 78 then (-j m (b ::ₘ b ::ₘ c ::ₘ 0) - j m (b ::ₘ c ::ₘ c ::ₘ 0)) else
  if i = 154 then (-j m (a ::ₘ a ::ₘ b ::ₘ 0) + j m (a ::ₘ a ::ₘ c ::ₘ 0) + j m (a ::ₘ b ::ₘ b ::ₘ 0) + j m (a ::ₘ c ::ₘ c ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0) - j m (a ::ₘ d ::ₘ d ::ₘ 0) - j m (b ::ₘ b ::ₘ d ::ₘ 0) + j m (b ::ₘ d ::ₘ d ::ₘ 0) - j m (c ::ₘ c ::ₘ e ::ₘ 0) - j m (c ::ₘ d ::ₘ d ::ₘ 0)) else
  if i = 148 then (-j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ b ::ₘ d ::ₘ 0) - j m (a ::ₘ b ::ₘ e ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0) - j m (a ::ₘ c ::ₘ e ::ₘ 0) - j m (a ::ₘ d ::ₘ e ::ₘ 0) - j m (b ::ₘ c ::ₘ d ::ₘ 0) - j m (b ::ₘ c ::ₘ e ::ₘ 0) - j m (b ::ₘ d ::ₘ e ::ₘ 0) - j m (c ::ₘ d ::ₘ e ::ₘ 0)) else
  if i = 130 then (-j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ b ::ₘ d ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0) - j m (b ::ₘ c ::ₘ d ::ₘ 0)) else
  if i = 76 then (-j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ c ::ₘ c ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0) - j m (b ::ₘ c ::ₘ c ::ₘ 0) - j m (b ::ₘ c ::ₘ d ::ₘ 0) - j m (c ::ₘ c ::ₘ d ::ₘ 0)) else
  if i = 142 then (j m (a ::ₘ a ::ₘ b ::ₘ 0) - j m (a ::ₘ a ::ₘ c ::ₘ 0) + j m (a ::ₘ b ::ₘ b ::ₘ 0) - j m (a ::ₘ b ::ₘ e ::ₘ 0) + j m (a ::ₘ c ::ₘ c ::ₘ 0) - j m (b ::ₘ b ::ₘ d ::ₘ 0) + j m (b ::ₘ d ::ₘ d ::ₘ 0) - j m (c ::ₘ c ::ₘ e ::ₘ 0)) else
  if i = 124 then (-j m (a ::ₘ b ::ₘ b ::ₘ 0) - j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ b ::ₘ d ::ₘ 0) - j m (a ::ₘ b ::ₘ e ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0) - j m (a ::ₘ d ::ₘ e ::ₘ 0) - j m (b ::ₘ b ::ₘ c ::ₘ 0) - j m (b ::ₘ b ::ₘ e ::ₘ 0) - j m (b ::ₘ c ::ₘ d ::ₘ 0) - j m (b ::ₘ c ::ₘ e ::ₘ 0) - j m (b ::ₘ d ::ₘ e ::ₘ 0) - j m (c ::ₘ d ::ₘ e ::ₘ 0)) else
  if i = 70 then (-j m (a ::ₘ b ::ₘ c ::ₘ 0)) else
  if i = 106 then (-j m (a ::ₘ b ::ₘ b ::ₘ 0) - j m (b ::ₘ b ::ₘ c ::ₘ 0)) else
  if i = 52 then (-j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0) - j m (b ::ₘ b ::ₘ c ::ₘ 0) - j m (b ::ₘ c ::ₘ c ::ₘ 0) - j m (b ::ₘ c ::ₘ d ::ₘ 0) - j m (c ::ₘ c ::ₘ d ::ₘ 0)) else
  if i = 146 then (-j m (a ::ₘ a ::ₘ c ::ₘ 0) - j m (a ::ₘ a ::ₘ d ::ₘ 0) - j m (a ::ₘ a ::ₘ e ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0) - j m (a ::ₘ d ::ₘ d ::ₘ 0) - j m (a ::ₘ d ::ₘ e ::ₘ 0) - j m (c ::ₘ d ::ₘ d ::ₘ 0) - j m (d ::ₘ d ::ₘ e ::ₘ 0)) else
  if i = 128 then (j m (a ::ₘ a ::ₘ b ::ₘ 0) + j m (a ::ₘ a ::ₘ c ::ₘ 0) - j m (a ::ₘ a ::ₘ d ::ₘ 0) - j m (a ::ₘ b ::ₘ b ::ₘ 0) - j m (a ::ₘ c ::ₘ c ::ₘ 0) + j m (b ::ₘ b ::ₘ d ::ₘ 0) - j m (b ::ₘ d ::ₘ d ::ₘ 0) + j m (c ::ₘ c ::ₘ e ::ₘ 0)) else
  if i = 74 then (-j m (a ::ₘ a ::ₘ c ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0) - j m (c ::ₘ d ::ₘ d ::ₘ 0)) else
  if i = 140 then (-j m (a ::ₘ a ::ₘ b ::ₘ 0) - j m (a ::ₘ a ::ₘ d ::ₘ 0) - j m (a ::ₘ a ::ₘ e ::ₘ 0) - j m (a ::ₘ b ::ₘ e ::ₘ 0) - j m (a ::ₘ d ::ₘ e ::ₘ 0)) else
  if i = 122 then (-j m (a ::ₘ a ::ₘ b ::ₘ 0) - j m (a ::ₘ a ::ₘ d ::ₘ 0) - j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ b ::ₘ d ::ₘ 0) - j m (a ::ₘ b ::ₘ e ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0) - j m (a ::ₘ d ::ₘ e ::ₘ 0) - j m (b ::ₘ c ::ₘ d ::ₘ 0) - j m (b ::ₘ d ::ₘ e ::ₘ 0)) else
  if i = 68 then (-j m (a ::ₘ a ::ₘ c ::ₘ 0) - j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0)) else
  if i = 104 then (j m (a ::ₘ a ::ₘ b ::ₘ 0) - j m (a ::ₘ a ::ₘ c ::ₘ 0) + j m (a ::ₘ b ::ₘ b ::ₘ 0) + j m (a ::ₘ c ::ₘ c ::ₘ 0) - j m (b ::ₘ b ::ₘ d ::ₘ 0) + j m (b ::ₘ d ::ₘ d ::ₘ 0) - j m (c ::ₘ c ::ₘ e ::ₘ 0)) else
  if i = 50 then (-j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0) - j m (b ::ₘ c ::ₘ d ::ₘ 0)) else
  if i = 116 then (-j m (a ::ₘ a ::ₘ b ::ₘ 0) - j m (a ::ₘ a ::ₘ d ::ₘ 0) - j m (a ::ₘ b ::ₘ e ::ₘ 0) - j m (a ::ₘ d ::ₘ e ::ₘ 0)) else
  if i = 62 then (j m (a ::ₘ a ::ₘ b ::ₘ 0) + j m (a ::ₘ a ::ₘ c ::ₘ 0) - j m (a ::ₘ b ::ₘ b ::ₘ 0) - j m (a ::ₘ c ::ₘ c ::ₘ 0) + j m (b ::ₘ b ::ₘ d ::ₘ 0) - j m (b ::ₘ d ::ₘ d ::ₘ 0) + j m (c ::ₘ c ::ₘ e ::ₘ 0)) else
  if i = 98 then (-j m (a ::ₘ b ::ₘ b ::ₘ 0) - j m (b ::ₘ b ::ₘ c ::ₘ 0) - j m (b ::ₘ b ::ₘ e ::ₘ 0)) else
  if i = 44 then (-j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0)) else
  if i = 26 then (-j m (b ::ₘ b ::ₘ c ::ₘ 0)) else
  0

def delta (m : M) (s : MS) : K :=
  if s.card = 6 ∧ s.count a < 3 ∧ s.count b < 3 ∧ s.count c < 3 ∧ s.count d < 3 ∧ s.count e < 2 then
    row m (s.count a + 3*s.count b + 9*s.count c + 27*s.count d + 81*s.count e)
  else 0

lemma small (m : M) (s : MS) (h : s.card ≤ 5) : delta m s = 0 :=
  ite_eq_right (by intro u;omega)

lemma trip (m : M) (s : MS) (x : I) : delta m (x ::ₘ x ::ₘ x ::ₘ s) = 0 := by
  apply ite_eq_right; cases x <;> simp
lemma endTwice (m : M) (s : MS) : delta m (e ::ₘ e ::ₘ s) = 0 := by
  apply ite_eq_right; simp

lemma raaa (m : M) : j (delta m) (a ::ₘ a ::ₘ a ::ₘ 0) = 0 := by
  change 0 + 0 - 0 - 0 + 0 + 0 - 0 - 0 - 0 = 0
  ring

lemma raab (m : M) : j (delta m) (a ::ₘ a ::ₘ b ::ₘ 0) = -j m (a ::ₘ a ::ₘ b ::ₘ 0) := by
  change (j m (a ::ₘ a ::ₘ b ::ₘ 0) - j m (a ::ₘ a ::ₘ c ::ₘ 0) + j m (a ::ₘ b ::ₘ b ::ₘ 0) + j m (a ::ₘ c ::ₘ c ::ₘ 0) - j m (b ::ₘ b ::ₘ d ::ₘ 0) + j m (b ::ₘ d ::ₘ d ::ₘ 0) - j m (c ::ₘ c ::ₘ e ::ₘ 0)) + (j m (a ::ₘ a ::ₘ b ::ₘ 0) + j m (a ::ₘ a ::ₘ c ::ₘ 0) - j m (a ::ₘ b ::ₘ b ::ₘ 0) - j m (a ::ₘ c ::ₘ c ::ₘ 0) + j m (b ::ₘ b ::ₘ d ::ₘ 0) - j m (b ::ₘ d ::ₘ d ::ₘ 0) + j m (c ::ₘ c ::ₘ e ::ₘ 0)) - 0 - 0 + 0 + 0 - 0 - 0 - 0 = -j m (a ::ₘ a ::ₘ b ::ₘ 0)
  have hz : (3 : K) = 0 := by decide
  linear_combination (j m (a ::ₘ a ::ₘ b ::ₘ 0)) * hz

lemma raac (m : M) : j (delta m) (a ::ₘ a ::ₘ c ::ₘ 0) = -j m (a ::ₘ a ::ₘ c ::ₘ 0) := by
  change 0 + (-j m (a ::ₘ a ::ₘ c ::ₘ 0) - j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0)) - 0 - (-j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0)) + 0 + 0 - 0 - 0 - 0 = -j m (a ::ₘ a ::ₘ c ::ₘ 0)
  ring

lemma raad (m : M) : j (delta m) (a ::ₘ a ::ₘ d ::ₘ 0) = -j m (a ::ₘ a ::ₘ d ::ₘ 0) := by
  change (j m (a ::ₘ a ::ₘ b ::ₘ 0) + j m (a ::ₘ a ::ₘ c ::ₘ 0) - j m (a ::ₘ a ::ₘ d ::ₘ 0) - j m (a ::ₘ b ::ₘ b ::ₘ 0) - j m (a ::ₘ c ::ₘ c ::ₘ 0) + j m (b ::ₘ b ::ₘ d ::ₘ 0) - j m (b ::ₘ d ::ₘ d ::ₘ 0) + j m (c ::ₘ c ::ₘ e ::ₘ 0)) + 0 - 0 - (j m (a ::ₘ a ::ₘ b ::ₘ 0) + j m (a ::ₘ a ::ₘ c ::ₘ 0) - j m (a ::ₘ b ::ₘ b ::ₘ 0) - j m (a ::ₘ c ::ₘ c ::ₘ 0) + j m (b ::ₘ b ::ₘ d ::ₘ 0) - j m (b ::ₘ d ::ₘ d ::ₘ 0) + j m (c ::ₘ c ::ₘ e ::ₘ 0)) + 0 + 0 - 0 - 0 - 0 = -j m (a ::ₘ a ::ₘ d ::ₘ 0)
  ring

lemma raae (m : M) : j (delta m) (a ::ₘ a ::ₘ e ::ₘ 0) = -j m (a ::ₘ a ::ₘ e ::ₘ 0) := by
  change 0 + (-j m (a ::ₘ a ::ₘ b ::ₘ 0) - j m (a ::ₘ a ::ₘ d ::ₘ 0) - j m (a ::ₘ a ::ₘ e ::ₘ 0) - j m (a ::ₘ b ::ₘ e ::ₘ 0) - j m (a ::ₘ d ::ₘ e ::ₘ 0)) - 0 - (-j m (a ::ₘ a ::ₘ b ::ₘ 0) - j m (a ::ₘ a ::ₘ d ::ₘ 0) - j m (a ::ₘ b ::ₘ e ::ₘ 0) - j m (a ::ₘ d ::ₘ e ::ₘ 0)) + 0 + 0 - 0 - 0 - 0 = -j m (a ::ₘ a ::ₘ e ::ₘ 0)
  ring

lemma rabb (m : M) : j (delta m) (a ::ₘ b ::ₘ b ::ₘ 0) = -j m (a ::ₘ b ::ₘ b ::ₘ 0) := by
  change (-j m (a ::ₘ b ::ₘ b ::ₘ 0) - j m (b ::ₘ b ::ₘ c ::ₘ 0)) + 0 - (-j m (b ::ₘ b ::ₘ c ::ₘ 0)) - 0 + 0 + 0 - 0 - 0 - 0 = -j m (a ::ₘ b ::ₘ b ::ₘ 0)
  ring

lemma rabc (m : M) : j (delta m) (a ::ₘ b ::ₘ c ::ₘ 0) = -j m (a ::ₘ b ::ₘ c ::ₘ 0) := by
  change 0 + (-j m (a ::ₘ b ::ₘ c ::ₘ 0)) - 0 - 0 + 0 + 0 - 0 - 0 - 0 = -j m (a ::ₘ b ::ₘ c ::ₘ 0)
  ring

lemma rabd (m : M) : j (delta m) (a ::ₘ b ::ₘ d ::ₘ 0) = -j m (a ::ₘ b ::ₘ d ::ₘ 0) := by
  change (-j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ b ::ₘ d ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0) - j m (b ::ₘ c ::ₘ d ::ₘ 0)) + 0 - (-j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0) - j m (b ::ₘ c ::ₘ d ::ₘ 0)) - 0 + 0 + 0 - 0 - 0 - 0 = -j m (a ::ₘ b ::ₘ d ::ₘ 0)
  ring

lemma rabe (m : M) : j (delta m) (a ::ₘ b ::ₘ e ::ₘ 0) = -j m (a ::ₘ b ::ₘ e ::ₘ 0) := by
  change 0 + (j m (a ::ₘ a ::ₘ b ::ₘ 0) - j m (a ::ₘ a ::ₘ c ::ₘ 0) + j m (a ::ₘ b ::ₘ b ::ₘ 0) - j m (a ::ₘ b ::ₘ e ::ₘ 0) + j m (a ::ₘ c ::ₘ c ::ₘ 0) - j m (b ::ₘ b ::ₘ d ::ₘ 0) + j m (b ::ₘ d ::ₘ d ::ₘ 0) - j m (c ::ₘ c ::ₘ e ::ₘ 0)) - (j m (a ::ₘ a ::ₘ b ::ₘ 0) - j m (a ::ₘ a ::ₘ c ::ₘ 0) + j m (a ::ₘ b ::ₘ b ::ₘ 0) + j m (a ::ₘ c ::ₘ c ::ₘ 0) - j m (b ::ₘ b ::ₘ d ::ₘ 0) + j m (b ::ₘ d ::ₘ d ::ₘ 0) - j m (c ::ₘ c ::ₘ e ::ₘ 0)) - 0 + 0 + 0 - 0 - 0 - 0 = -j m (a ::ₘ b ::ₘ e ::ₘ 0)
  ring

lemma racc (m : M) : j (delta m) (a ::ₘ c ::ₘ c ::ₘ 0) = -j m (a ::ₘ c ::ₘ c ::ₘ 0) := by
  change 0 + (-j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ c ::ₘ c ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0) - j m (b ::ₘ c ::ₘ c ::ₘ 0) - j m (b ::ₘ c ::ₘ d ::ₘ 0) - j m (c ::ₘ c ::ₘ d ::ₘ 0)) - 0 - (-j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0) - j m (b ::ₘ b ::ₘ c ::ₘ 0) - j m (b ::ₘ c ::ₘ c ::ₘ 0) - j m (b ::ₘ c ::ₘ d ::ₘ 0) - j m (c ::ₘ c ::ₘ d ::ₘ 0)) + 0 + (-j m (b ::ₘ b ::ₘ c ::ₘ 0)) - 0 - 0 - 0 = -j m (a ::ₘ c ::ₘ c ::ₘ 0)
  ring

lemma racd (m : M) : j (delta m) (a ::ₘ c ::ₘ d ::ₘ 0) = -j m (a ::ₘ c ::ₘ d ::ₘ 0) := by
  change 0 + 0 - 0 - (-j m (a ::ₘ b ::ₘ c ::ₘ 0)) + 0 + (-j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0)) - 0 - 0 - 0 = -j m (a ::ₘ c ::ₘ d ::ₘ 0)
  ring

lemma race (m : M) : j (delta m) (a ::ₘ c ::ₘ e ::ₘ 0) = -j m (a ::ₘ c ::ₘ e ::ₘ 0) := by
  change 0 + (-j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ b ::ₘ d ::ₘ 0) - j m (a ::ₘ b ::ₘ e ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0) - j m (a ::ₘ c ::ₘ e ::ₘ 0) - j m (a ::ₘ d ::ₘ e ::ₘ 0) - j m (b ::ₘ c ::ₘ d ::ₘ 0) - j m (b ::ₘ c ::ₘ e ::ₘ 0) - j m (b ::ₘ d ::ₘ e ::ₘ 0) - j m (c ::ₘ d ::ₘ e ::ₘ 0)) - 0 - (-j m (a ::ₘ b ::ₘ b ::ₘ 0) - j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ b ::ₘ d ::ₘ 0) - j m (a ::ₘ b ::ₘ e ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0) - j m (a ::ₘ d ::ₘ e ::ₘ 0) - j m (b ::ₘ b ::ₘ c ::ₘ 0) - j m (b ::ₘ b ::ₘ e ::ₘ 0) - j m (b ::ₘ c ::ₘ d ::ₘ 0) - j m (b ::ₘ c ::ₘ e ::ₘ 0) - j m (b ::ₘ d ::ₘ e ::ₘ 0) - j m (c ::ₘ d ::ₘ e ::ₘ 0)) + 0 + (-j m (a ::ₘ b ::ₘ b ::ₘ 0) - j m (b ::ₘ b ::ₘ c ::ₘ 0) - j m (b ::ₘ b ::ₘ e ::ₘ 0)) - 0 - 0 - 0 = -j m (a ::ₘ c ::ₘ e ::ₘ 0)
  ring

lemma radd (m : M) : j (delta m) (a ::ₘ d ::ₘ d ::ₘ 0) = -j m (a ::ₘ d ::ₘ d ::ₘ 0) := by
  change (-j m (a ::ₘ a ::ₘ b ::ₘ 0) + j m (a ::ₘ a ::ₘ c ::ₘ 0) + j m (a ::ₘ b ::ₘ b ::ₘ 0) + j m (a ::ₘ c ::ₘ c ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0) - j m (a ::ₘ d ::ₘ d ::ₘ 0) - j m (b ::ₘ b ::ₘ d ::ₘ 0) + j m (b ::ₘ d ::ₘ d ::ₘ 0) - j m (c ::ₘ c ::ₘ e ::ₘ 0) - j m (c ::ₘ d ::ₘ d ::ₘ 0)) + 0 - (-j m (a ::ₘ a ::ₘ c ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0) - j m (c ::ₘ d ::ₘ d ::ₘ 0)) - 0 + 0 + (j m (a ::ₘ a ::ₘ b ::ₘ 0) + j m (a ::ₘ a ::ₘ c ::ₘ 0) - j m (a ::ₘ b ::ₘ b ::ₘ 0) - j m (a ::ₘ c ::ₘ c ::ₘ 0) + j m (b ::ₘ b ::ₘ d ::ₘ 0) - j m (b ::ₘ d ::ₘ d ::ₘ 0) + j m (c ::ₘ c ::ₘ e ::ₘ 0)) - 0 - 0 - 0 = -j m (a ::ₘ d ::ₘ d ::ₘ 0)
  have hz : (3 : K) = 0 := by decide
  linear_combination (j m (a ::ₘ a ::ₘ c ::ₘ 0)) * hz

lemma rade (m : M) : j (delta m) (a ::ₘ d ::ₘ e ::ₘ 0) = -j m (a ::ₘ d ::ₘ e ::ₘ 0) := by
  change 0 + 0 - (j m (a ::ₘ a ::ₘ b ::ₘ 0) + j m (a ::ₘ a ::ₘ c ::ₘ 0) - j m (a ::ₘ a ::ₘ d ::ₘ 0) - j m (a ::ₘ b ::ₘ b ::ₘ 0) - j m (a ::ₘ c ::ₘ c ::ₘ 0) + j m (b ::ₘ b ::ₘ d ::ₘ 0) - j m (b ::ₘ d ::ₘ d ::ₘ 0) + j m (c ::ₘ c ::ₘ e ::ₘ 0)) - (j m (a ::ₘ a ::ₘ b ::ₘ 0) - j m (a ::ₘ a ::ₘ c ::ₘ 0) + j m (a ::ₘ b ::ₘ b ::ₘ 0) - j m (a ::ₘ b ::ₘ e ::ₘ 0) + j m (a ::ₘ c ::ₘ c ::ₘ 0) - j m (b ::ₘ b ::ₘ d ::ₘ 0) + j m (b ::ₘ d ::ₘ d ::ₘ 0) - j m (c ::ₘ c ::ₘ e ::ₘ 0)) + 0 + (-j m (a ::ₘ a ::ₘ b ::ₘ 0) - j m (a ::ₘ a ::ₘ d ::ₘ 0) - j m (a ::ₘ b ::ₘ e ::ₘ 0) - j m (a ::ₘ d ::ₘ e ::ₘ 0)) - 0 - 0 - 0 = -j m (a ::ₘ d ::ₘ e ::ₘ 0)
  have hz : (3 : K) = 0 := by decide
  linear_combination (-j m (a ::ₘ a ::ₘ b ::ₘ 0)) * hz

lemma raee (m : M) : j (delta m) (a ::ₘ e ::ₘ e ::ₘ 0) = 0 := by
  change 0 + 0 - 0 - 0 + 0 + 0 - 0 - 0 - 0 = 0
  ring

lemma rbbb (m : M) : j (delta m) (b ::ₘ b ::ₘ b ::ₘ 0) = 0 := by
  change 0 + 0 - 0 - 0 + 0 + 0 - 0 - 0 - 0 = 0
  ring

lemma rbbc (m : M) : j (delta m) (b ::ₘ b ::ₘ c ::ₘ 0) = -j m (b ::ₘ b ::ₘ c ::ₘ 0) := by
  change 0 + 0 - 0 - 0 + (-j m (b ::ₘ b ::ₘ c ::ₘ 0)) + 0 - 0 - 0 - 0 = -j m (b ::ₘ b ::ₘ c ::ₘ 0)
  ring

lemma rbbd (m : M) : j (delta m) (b ::ₘ b ::ₘ d ::ₘ 0) = -j m (b ::ₘ b ::ₘ d ::ₘ 0) := by
  change (-j m (b ::ₘ b ::ₘ c ::ₘ 0) - j m (b ::ₘ b ::ₘ d ::ₘ 0) - j m (b ::ₘ c ::ₘ c ::ₘ 0) - j m (b ::ₘ c ::ₘ d ::ₘ 0) - j m (c ::ₘ c ::ₘ d ::ₘ 0)) + 0 - (-j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0) - j m (b ::ₘ b ::ₘ c ::ₘ 0) - j m (b ::ₘ c ::ₘ c ::ₘ 0) - j m (b ::ₘ c ::ₘ d ::ₘ 0) - j m (c ::ₘ c ::ₘ d ::ₘ 0)) - 0 + (-j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0)) + 0 - 0 - 0 - 0 = -j m (b ::ₘ b ::ₘ d ::ₘ 0)
  ring

lemma rbbe (m : M) : j (delta m) (b ::ₘ b ::ₘ e ::ₘ 0) = -j m (b ::ₘ b ::ₘ e ::ₘ 0) := by
  change 0 + 0 - (-j m (a ::ₘ b ::ₘ b ::ₘ 0) - j m (b ::ₘ b ::ₘ c ::ₘ 0)) - 0 + (-j m (a ::ₘ b ::ₘ b ::ₘ 0) - j m (b ::ₘ b ::ₘ c ::ₘ 0) - j m (b ::ₘ b ::ₘ e ::ₘ 0)) + 0 - 0 - 0 - 0 = -j m (b ::ₘ b ::ₘ e ::ₘ 0)
  ring

lemma rbcc (m : M) : j (delta m) (b ::ₘ c ::ₘ c ::ₘ 0) = -j m (b ::ₘ c ::ₘ c ::ₘ 0) := by
  change 0 + (-j m (b ::ₘ b ::ₘ c ::ₘ 0) - j m (b ::ₘ c ::ₘ c ::ₘ 0)) - 0 - 0 + 0 + 0 - (-j m (b ::ₘ b ::ₘ c ::ₘ 0)) - 0 - 0 = -j m (b ::ₘ c ::ₘ c ::ₘ 0)
  ring

lemma rbcd (m : M) : j (delta m) (b ::ₘ c ::ₘ d ::ₘ 0) = -j m (b ::ₘ c ::ₘ d ::ₘ 0) := by
  change 0 + 0 - 0 - 0 + (-j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0) - j m (b ::ₘ c ::ₘ d ::ₘ 0)) + 0 - (-j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0)) - 0 - 0 = -j m (b ::ₘ c ::ₘ d ::ₘ 0)
  ring

lemma rbce (m : M) : j (delta m) (b ::ₘ c ::ₘ e ::ₘ 0) = -j m (b ::ₘ c ::ₘ e ::ₘ 0) := by
  change 0 + (-j m (a ::ₘ a ::ₘ b ::ₘ 0) + j m (a ::ₘ a ::ₘ c ::ₘ 0) + j m (a ::ₘ b ::ₘ b ::ₘ 0) - j m (a ::ₘ c ::ₘ c ::ₘ 0) - j m (b ::ₘ b ::ₘ c ::ₘ 0) + j m (b ::ₘ b ::ₘ d ::ₘ 0) - j m (b ::ₘ b ::ₘ e ::ₘ 0) - j m (b ::ₘ c ::ₘ e ::ₘ 0) - j m (b ::ₘ d ::ₘ d ::ₘ 0) + j m (c ::ₘ c ::ₘ e ::ₘ 0)) - 0 - 0 + (j m (a ::ₘ a ::ₘ b ::ₘ 0) - j m (a ::ₘ a ::ₘ c ::ₘ 0) + j m (a ::ₘ b ::ₘ b ::ₘ 0) + j m (a ::ₘ c ::ₘ c ::ₘ 0) - j m (b ::ₘ b ::ₘ d ::ₘ 0) + j m (b ::ₘ d ::ₘ d ::ₘ 0) - j m (c ::ₘ c ::ₘ e ::ₘ 0)) + 0 - (-j m (a ::ₘ b ::ₘ b ::ₘ 0) - j m (b ::ₘ b ::ₘ c ::ₘ 0) - j m (b ::ₘ b ::ₘ e ::ₘ 0)) - 0 - 0 = -j m (b ::ₘ c ::ₘ e ::ₘ 0)
  have hz : (3 : K) = 0 := by decide
  linear_combination (j m (a ::ₘ b ::ₘ b ::ₘ 0)) * hz

lemma rbdd (m : M) : j (delta m) (b ::ₘ d ::ₘ d ::ₘ 0) = -j m (b ::ₘ d ::ₘ d ::ₘ 0) := by
  change (j m (a ::ₘ a ::ₘ b ::ₘ 0) - j m (a ::ₘ a ::ₘ c ::ₘ 0) - j m (a ::ₘ b ::ₘ b ::ₘ 0) + j m (a ::ₘ c ::ₘ c ::ₘ 0) + j m (b ::ₘ b ::ₘ d ::ₘ 0) - j m (b ::ₘ c ::ₘ c ::ₘ 0) - j m (b ::ₘ c ::ₘ d ::ₘ 0) + j m (b ::ₘ d ::ₘ d ::ₘ 0) - j m (c ::ₘ c ::ₘ d ::ₘ 0) + j m (c ::ₘ c ::ₘ e ::ₘ 0)) + 0 - (-j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ c ::ₘ c ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0) - j m (b ::ₘ c ::ₘ c ::ₘ 0) - j m (b ::ₘ c ::ₘ d ::ₘ 0) - j m (c ::ₘ c ::ₘ d ::ₘ 0)) - 0 + (-j m (a ::ₘ a ::ₘ c ::ₘ 0) - j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0)) + 0 - (j m (a ::ₘ a ::ₘ b ::ₘ 0) + j m (a ::ₘ a ::ₘ c ::ₘ 0) - j m (a ::ₘ b ::ₘ b ::ₘ 0) - j m (a ::ₘ c ::ₘ c ::ₘ 0) + j m (b ::ₘ b ::ₘ d ::ₘ 0) - j m (b ::ₘ d ::ₘ d ::ₘ 0) + j m (c ::ₘ c ::ₘ e ::ₘ 0)) - 0 - 0 = -j m (b ::ₘ d ::ₘ d ::ₘ 0)
  have hz : (3 : K) = 0 := by decide
  linear_combination (-j m (a ::ₘ a ::ₘ c ::ₘ 0) + j m (a ::ₘ c ::ₘ c ::ₘ 0) + j m (b ::ₘ d ::ₘ d ::ₘ 0)) * hz

lemma rbde (m : M) : j (delta m) (b ::ₘ d ::ₘ e ::ₘ 0) = -j m (b ::ₘ d ::ₘ e ::ₘ 0) := by
  change 0 + 0 - (-j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ b ::ₘ d ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0) - j m (b ::ₘ c ::ₘ d ::ₘ 0)) - 0 + (-j m (a ::ₘ a ::ₘ b ::ₘ 0) - j m (a ::ₘ a ::ₘ d ::ₘ 0) - j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ b ::ₘ d ::ₘ 0) - j m (a ::ₘ b ::ₘ e ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0) - j m (a ::ₘ d ::ₘ e ::ₘ 0) - j m (b ::ₘ c ::ₘ d ::ₘ 0) - j m (b ::ₘ d ::ₘ e ::ₘ 0)) + 0 - (-j m (a ::ₘ a ::ₘ b ::ₘ 0) - j m (a ::ₘ a ::ₘ d ::ₘ 0) - j m (a ::ₘ b ::ₘ e ::ₘ 0) - j m (a ::ₘ d ::ₘ e ::ₘ 0)) - 0 - 0 = -j m (b ::ₘ d ::ₘ e ::ₘ 0)
  ring

lemma rbee (m : M) : j (delta m) (b ::ₘ e ::ₘ e ::ₘ 0) = 0 := by
  change 0 + 0 - 0 - 0 + 0 + 0 - 0 - 0 - 0 = 0
  ring

lemma rccc (m : M) : j (delta m) (c ::ₘ c ::ₘ c ::ₘ 0) = 0 := by
  change 0 + 0 - 0 - 0 + 0 + 0 - 0 - 0 - 0 = 0
  ring

lemma rccd (m : M) : j (delta m) (c ::ₘ c ::ₘ d ::ₘ 0) = -j m (c ::ₘ c ::ₘ d ::ₘ 0) := by
  change 0 + 0 - 0 - (-j m (b ::ₘ b ::ₘ c ::ₘ 0) - j m (b ::ₘ c ::ₘ c ::ₘ 0)) + 0 + (-j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0) - j m (b ::ₘ b ::ₘ c ::ₘ 0) - j m (b ::ₘ c ::ₘ c ::ₘ 0) - j m (b ::ₘ c ::ₘ d ::ₘ 0) - j m (c ::ₘ c ::ₘ d ::ₘ 0)) - (-j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0) - j m (b ::ₘ c ::ₘ d ::ₘ 0)) - 0 - 0 = -j m (c ::ₘ c ::ₘ d ::ₘ 0)
  ring

lemma rcce (m : M) : j (delta m) (c ::ₘ c ::ₘ e ::ₘ 0) = -j m (c ::ₘ c ::ₘ e ::ₘ 0) := by
  change 0 + (j m (a ::ₘ a ::ₘ b ::ₘ 0) - j m (a ::ₘ a ::ₘ c ::ₘ 0) - j m (a ::ₘ b ::ₘ b ::ₘ 0) + j m (a ::ₘ c ::ₘ c ::ₘ 0) + j m (b ::ₘ b ::ₘ d ::ₘ 0) - j m (b ::ₘ c ::ₘ c ::ₘ 0) - j m (b ::ₘ c ::ₘ d ::ₘ 0) + j m (b ::ₘ d ::ₘ d ::ₘ 0) - j m (c ::ₘ c ::ₘ d ::ₘ 0) + j m (c ::ₘ c ::ₘ e ::ₘ 0)) - 0 - (-j m (b ::ₘ b ::ₘ c ::ₘ 0) - j m (b ::ₘ b ::ₘ d ::ₘ 0) - j m (b ::ₘ c ::ₘ c ::ₘ 0) - j m (b ::ₘ c ::ₘ d ::ₘ 0) - j m (c ::ₘ c ::ₘ d ::ₘ 0)) + 0 + (-j m (a ::ₘ b ::ₘ b ::ₘ 0) - j m (b ::ₘ b ::ₘ c ::ₘ 0)) - (j m (a ::ₘ a ::ₘ b ::ₘ 0) - j m (a ::ₘ a ::ₘ c ::ₘ 0) + j m (a ::ₘ b ::ₘ b ::ₘ 0) + j m (a ::ₘ c ::ₘ c ::ₘ 0) - j m (b ::ₘ b ::ₘ d ::ₘ 0) + j m (b ::ₘ d ::ₘ d ::ₘ 0) - j m (c ::ₘ c ::ₘ e ::ₘ 0)) - 0 - 0 = -j m (c ::ₘ c ::ₘ e ::ₘ 0)
  have hz : (3 : K) = 0 := by decide
  linear_combination (-j m (a ::ₘ b ::ₘ b ::ₘ 0) + j m (b ::ₘ b ::ₘ d ::ₘ 0) + j m (c ::ₘ c ::ₘ e ::ₘ 0)) * hz

lemma rcdd (m : M) : j (delta m) (c ::ₘ d ::ₘ d ::ₘ 0) = -j m (c ::ₘ d ::ₘ d ::ₘ 0) := by
  change 0 + 0 - 0 - 0 + (-j m (a ::ₘ a ::ₘ c ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0) - j m (c ::ₘ d ::ₘ d ::ₘ 0)) + (-j m (a ::ₘ b ::ₘ c ::ₘ 0)) - (-j m (a ::ₘ a ::ₘ c ::ₘ 0) - j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0)) - 0 - 0 = -j m (c ::ₘ d ::ₘ d ::ₘ 0)
  ring

lemma rcde (m : M) : j (delta m) (c ::ₘ d ::ₘ e ::ₘ 0) = -j m (c ::ₘ d ::ₘ e ::ₘ 0) := by
  change 0 + 0 - 0 - (-j m (a ::ₘ a ::ₘ b ::ₘ 0) + j m (a ::ₘ a ::ₘ c ::ₘ 0) + j m (a ::ₘ b ::ₘ b ::ₘ 0) - j m (a ::ₘ c ::ₘ c ::ₘ 0) - j m (b ::ₘ b ::ₘ c ::ₘ 0) + j m (b ::ₘ b ::ₘ d ::ₘ 0) - j m (b ::ₘ b ::ₘ e ::ₘ 0) - j m (b ::ₘ c ::ₘ e ::ₘ 0) - j m (b ::ₘ d ::ₘ d ::ₘ 0) + j m (c ::ₘ c ::ₘ e ::ₘ 0)) + (j m (a ::ₘ a ::ₘ b ::ₘ 0) + j m (a ::ₘ a ::ₘ c ::ₘ 0) - j m (a ::ₘ a ::ₘ d ::ₘ 0) - j m (a ::ₘ b ::ₘ b ::ₘ 0) - j m (a ::ₘ c ::ₘ c ::ₘ 0) + j m (b ::ₘ b ::ₘ d ::ₘ 0) - j m (b ::ₘ d ::ₘ d ::ₘ 0) + j m (c ::ₘ c ::ₘ e ::ₘ 0)) + (-j m (a ::ₘ b ::ₘ b ::ₘ 0) - j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ b ::ₘ d ::ₘ 0) - j m (a ::ₘ b ::ₘ e ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0) - j m (a ::ₘ d ::ₘ e ::ₘ 0) - j m (b ::ₘ b ::ₘ c ::ₘ 0) - j m (b ::ₘ b ::ₘ e ::ₘ 0) - j m (b ::ₘ c ::ₘ d ::ₘ 0) - j m (b ::ₘ c ::ₘ e ::ₘ 0) - j m (b ::ₘ d ::ₘ e ::ₘ 0) - j m (c ::ₘ d ::ₘ e ::ₘ 0)) - (-j m (a ::ₘ a ::ₘ b ::ₘ 0) - j m (a ::ₘ a ::ₘ d ::ₘ 0) - j m (a ::ₘ b ::ₘ c ::ₘ 0) - j m (a ::ₘ b ::ₘ d ::ₘ 0) - j m (a ::ₘ b ::ₘ e ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0) - j m (a ::ₘ d ::ₘ e ::ₘ 0) - j m (b ::ₘ c ::ₘ d ::ₘ 0) - j m (b ::ₘ d ::ₘ e ::ₘ 0)) - 0 - 0 = -j m (c ::ₘ d ::ₘ e ::ₘ 0)
  have hz : (3 : K) = 0 := by decide
  linear_combination (j m (a ::ₘ a ::ₘ b ::ₘ 0) - j m (a ::ₘ b ::ₘ b ::ₘ 0)) * hz

lemma rcee (m : M) : j (delta m) (c ::ₘ e ::ₘ e ::ₘ 0) = 0 := by
  change 0 + 0 - 0 - 0 + 0 + 0 - 0 - 0 - 0 = 0
  ring

lemma rddd (m : M) : j (delta m) (d ::ₘ d ::ₘ d ::ₘ 0) = 0 := by
  change 0 + 0 - 0 - 0 + 0 + 0 - 0 - 0 - 0 = 0
  ring

lemma rdde (m : M) : j (delta m) (d ::ₘ d ::ₘ e ::ₘ 0) = -j m (d ::ₘ d ::ₘ e ::ₘ 0) := by
  change 0 + 0 - (-j m (a ::ₘ a ::ₘ b ::ₘ 0) + j m (a ::ₘ a ::ₘ c ::ₘ 0) + j m (a ::ₘ b ::ₘ b ::ₘ 0) + j m (a ::ₘ c ::ₘ c ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0) - j m (a ::ₘ d ::ₘ d ::ₘ 0) - j m (b ::ₘ b ::ₘ d ::ₘ 0) + j m (b ::ₘ d ::ₘ d ::ₘ 0) - j m (c ::ₘ c ::ₘ e ::ₘ 0) - j m (c ::ₘ d ::ₘ d ::ₘ 0)) - 0 + (-j m (a ::ₘ a ::ₘ c ::ₘ 0) - j m (a ::ₘ a ::ₘ d ::ₘ 0) - j m (a ::ₘ a ::ₘ e ::ₘ 0) - j m (a ::ₘ c ::ₘ d ::ₘ 0) - j m (a ::ₘ d ::ₘ d ::ₘ 0) - j m (a ::ₘ d ::ₘ e ::ₘ 0) - j m (c ::ₘ d ::ₘ d ::ₘ 0) - j m (d ::ₘ d ::ₘ e ::ₘ 0)) + (j m (a ::ₘ a ::ₘ b ::ₘ 0) - j m (a ::ₘ a ::ₘ c ::ₘ 0) + j m (a ::ₘ b ::ₘ b ::ₘ 0) - j m (a ::ₘ b ::ₘ e ::ₘ 0) + j m (a ::ₘ c ::ₘ c ::ₘ 0) - j m (b ::ₘ b ::ₘ d ::ₘ 0) + j m (b ::ₘ d ::ₘ d ::ₘ 0) - j m (c ::ₘ c ::ₘ e ::ₘ 0)) - (-j m (a ::ₘ a ::ₘ b ::ₘ 0) - j m (a ::ₘ a ::ₘ d ::ₘ 0) - j m (a ::ₘ a ::ₘ e ::ₘ 0) - j m (a ::ₘ b ::ₘ e ::ₘ 0) - j m (a ::ₘ d ::ₘ e ::ₘ 0)) - 0 - 0 = -j m (d ::ₘ d ::ₘ e ::ₘ 0)
  have hz : (3 : K) = 0 := by decide
  linear_combination (j m (a ::ₘ a ::ₘ b ::ₘ 0) - j m (a ::ₘ a ::ₘ c ::ₘ 0)) * hz

lemma rdee (m : M) : j (delta m) (d ::ₘ e ::ₘ e ::ₘ 0) = 0 := by
  change 0 + 0 - 0 - 0 + 0 + 0 - 0 - 0 - 0 = 0
  ring

lemma reee (m : M) : j (delta m) (e ::ₘ e ::ₘ e ::ₘ 0) = 0 := by
  change 0 + 0 - 0 - 0 + 0 + 0 - 0 - 0 - 0 = 0
  ring

end Sect210.Grid
end
end

-- source Cancel210
section
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column
noncomputable section
namespace Sect210.Grid
open I
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000


/-- A 3-multiset either reduces by a field/top equation or has an inverse pairing row. -/
lemma cancel {m : M} (h : Ok m 2) (fh : ∀ i s, Multiset.card s ≤ 3 → m (i ::ₘ i ::ₘ i ::ₘ s) = m (i ::ₘ s))
    (th : ∀ s, Multiset.card s ≤ 4 → m (e ::ₘ e ::ₘ s) = m s) (s : MS) (hs : s.card = 3) : j (delta m) s = -j m s := by

  have vanish (s t : MS) (le : t.card ≤ 2)
      (same : ∀ g : MS, g.card ≤ 3 → m (g+s) = m (g+t)) : j m s = 0 := by
    have g (u v w : I) : m (u ::ₘ v ::ₘ w ::ₘ s)=m (u ::ₘ v ::ₘ w ::ₘ t) := by
      simpa using same (u ::ₘ v ::ₘ w ::ₘ 0) (by simp)
    have l (u : I) : m (u ::ₘ s)=m (u ::ₘ t) := by
      simpa using same (u ::ₘ 0) (by simp)
    unfold j; simp only [g,l];exact h.cubic t le
  have fx (i : I) : j m (i ::ₘ i ::ₘ i ::ₘ 0) = 0 := by
    apply vanish _ (i ::ₘ 0) (by simp)
    intro g hg;rw [add_comm g,add_comm g];simp only [Multiset.cons_add,zero_add]
    exact fh i g hg
  have ex (i : I) : j m (i ::ₘ e ::ₘ e ::ₘ 0) = 0 := by
    apply vanish _ (i ::ₘ 0) (by simp)
    intro g hg; rw [Multiset.cons_swap i e,Multiset.cons_swap i e,add_comm g,add_comm g]
    simp only [Multiset.cons_add,zero_add]
    exact th _ (by simp;omega)
  obtain ⟨x,y,z,rfl⟩ := Multiset.card_eq_three.mp hs
  cases x <;> cases y <;> cases z
  · rw [show ({a,a,a} : MS) = (a ::ₘ a ::ₘ a ::ₘ 0) by decide]
    rw [raaa, fx,neg_zero]
  · exact raab m
  · exact raac m
  · exact raad m
  · exact raae m
  · rw [show ({a,b,a} : MS) = (a ::ₘ a ::ₘ b ::ₘ 0) by decide]
    exact raab m
  · exact rabb m
  · exact rabc m
  · exact rabd m
  · exact rabe m
  · rw [show ({a,c,a} : MS) = (a ::ₘ a ::ₘ c ::ₘ 0) by decide]
    exact raac m
  · rw [show ({a,c,b} : MS) = (a ::ₘ b ::ₘ c ::ₘ 0) by decide]
    exact rabc m
  · exact racc m
  · exact racd m
  · exact race m
  · rw [show ({a,d,a} : MS) = (a ::ₘ a ::ₘ d ::ₘ 0) by decide]
    exact raad m
  · rw [show ({a,d,b} : MS) = (a ::ₘ b ::ₘ d ::ₘ 0) by decide]
    exact rabd m
  · rw [show ({a,d,c} : MS) = (a ::ₘ c ::ₘ d ::ₘ 0) by decide]
    exact racd m
  · exact radd m
  · exact rade m
  · rw [show ({a,e,a} : MS) = (a ::ₘ a ::ₘ e ::ₘ 0) by decide]
    exact raae m
  · rw [show ({a,e,b} : MS) = (a ::ₘ b ::ₘ e ::ₘ 0) by decide]
    exact rabe m
  · rw [show ({a,e,c} : MS) = (a ::ₘ c ::ₘ e ::ₘ 0) by decide]
    exact race m
  · rw [show ({a,e,d} : MS) = (a ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rade m
  · rw [show ({a,e,e} : MS) = (a ::ₘ e ::ₘ e ::ₘ 0) by decide]
    rw [raee, ex,neg_zero]
  · rw [show ({b,a,a} : MS) = (a ::ₘ a ::ₘ b ::ₘ 0) by decide]
    exact raab m
  · rw [show ({b,a,b} : MS) = (a ::ₘ b ::ₘ b ::ₘ 0) by decide]
    exact rabb m
  · rw [show ({b,a,c} : MS) = (a ::ₘ b ::ₘ c ::ₘ 0) by decide]
    exact rabc m
  · rw [show ({b,a,d} : MS) = (a ::ₘ b ::ₘ d ::ₘ 0) by decide]
    exact rabd m
  · rw [show ({b,a,e} : MS) = (a ::ₘ b ::ₘ e ::ₘ 0) by decide]
    exact rabe m
  · rw [show ({b,b,a} : MS) = (a ::ₘ b ::ₘ b ::ₘ 0) by decide]
    exact rabb m
  · rw [show ({b,b,b} : MS) = (b ::ₘ b ::ₘ b ::ₘ 0) by decide]
    rw [rbbb, fx,neg_zero]
  · exact rbbc m
  · exact rbbd m
  · exact rbbe m
  · rw [show ({b,c,a} : MS) = (a ::ₘ b ::ₘ c ::ₘ 0) by decide]
    exact rabc m
  · rw [show ({b,c,b} : MS) = (b ::ₘ b ::ₘ c ::ₘ 0) by decide]
    exact rbbc m
  · exact rbcc m
  · exact rbcd m
  · exact rbce m
  · rw [show ({b,d,a} : MS) = (a ::ₘ b ::ₘ d ::ₘ 0) by decide]
    exact rabd m
  · rw [show ({b,d,b} : MS) = (b ::ₘ b ::ₘ d ::ₘ 0) by decide]
    exact rbbd m
  · rw [show ({b,d,c} : MS) = (b ::ₘ c ::ₘ d ::ₘ 0) by decide]
    exact rbcd m
  · exact rbdd m
  · exact rbde m
  · rw [show ({b,e,a} : MS) = (a ::ₘ b ::ₘ e ::ₘ 0) by decide]
    exact rabe m
  · rw [show ({b,e,b} : MS) = (b ::ₘ b ::ₘ e ::ₘ 0) by decide]
    exact rbbe m
  · rw [show ({b,e,c} : MS) = (b ::ₘ c ::ₘ e ::ₘ 0) by decide]
    exact rbce m
  · rw [show ({b,e,d} : MS) = (b ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rbde m
  · rw [show ({b,e,e} : MS) = (b ::ₘ e ::ₘ e ::ₘ 0) by decide]
    rw [rbee, ex,neg_zero]
  · rw [show ({c,a,a} : MS) = (a ::ₘ a ::ₘ c ::ₘ 0) by decide]
    exact raac m
  · rw [show ({c,a,b} : MS) = (a ::ₘ b ::ₘ c ::ₘ 0) by decide]
    exact rabc m
  · rw [show ({c,a,c} : MS) = (a ::ₘ c ::ₘ c ::ₘ 0) by decide]
    exact racc m
  · rw [show ({c,a,d} : MS) = (a ::ₘ c ::ₘ d ::ₘ 0) by decide]
    exact racd m
  · rw [show ({c,a,e} : MS) = (a ::ₘ c ::ₘ e ::ₘ 0) by decide]
    exact race m
  · rw [show ({c,b,a} : MS) = (a ::ₘ b ::ₘ c ::ₘ 0) by decide]
    exact rabc m
  · rw [show ({c,b,b} : MS) = (b ::ₘ b ::ₘ c ::ₘ 0) by decide]
    exact rbbc m
  · rw [show ({c,b,c} : MS) = (b ::ₘ c ::ₘ c ::ₘ 0) by decide]
    exact rbcc m
  · rw [show ({c,b,d} : MS) = (b ::ₘ c ::ₘ d ::ₘ 0) by decide]
    exact rbcd m
  · rw [show ({c,b,e} : MS) = (b ::ₘ c ::ₘ e ::ₘ 0) by decide]
    exact rbce m
  · rw [show ({c,c,a} : MS) = (a ::ₘ c ::ₘ c ::ₘ 0) by decide]
    exact racc m
  · rw [show ({c,c,b} : MS) = (b ::ₘ c ::ₘ c ::ₘ 0) by decide]
    exact rbcc m
  · rw [show ({c,c,c} : MS) = (c ::ₘ c ::ₘ c ::ₘ 0) by decide]
    rw [rccc, fx,neg_zero]
  · exact rccd m
  · exact rcce m
  · rw [show ({c,d,a} : MS) = (a ::ₘ c ::ₘ d ::ₘ 0) by decide]
    exact racd m
  · rw [show ({c,d,b} : MS) = (b ::ₘ c ::ₘ d ::ₘ 0) by decide]
    exact rbcd m
  · rw [show ({c,d,c} : MS) = (c ::ₘ c ::ₘ d ::ₘ 0) by decide]
    exact rccd m
  · exact rcdd m
  · exact rcde m
  · rw [show ({c,e,a} : MS) = (a ::ₘ c ::ₘ e ::ₘ 0) by decide]
    exact race m
  · rw [show ({c,e,b} : MS) = (b ::ₘ c ::ₘ e ::ₘ 0) by decide]
    exact rbce m
  · rw [show ({c,e,c} : MS) = (c ::ₘ c ::ₘ e ::ₘ 0) by decide]
    exact rcce m
  · rw [show ({c,e,d} : MS) = (c ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rcde m
  · rw [show ({c,e,e} : MS) = (c ::ₘ e ::ₘ e ::ₘ 0) by decide]
    rw [rcee, ex,neg_zero]
  · rw [show ({d,a,a} : MS) = (a ::ₘ a ::ₘ d ::ₘ 0) by decide]
    exact raad m
  · rw [show ({d,a,b} : MS) = (a ::ₘ b ::ₘ d ::ₘ 0) by decide]
    exact rabd m
  · rw [show ({d,a,c} : MS) = (a ::ₘ c ::ₘ d ::ₘ 0) by decide]
    exact racd m
  · rw [show ({d,a,d} : MS) = (a ::ₘ d ::ₘ d ::ₘ 0) by decide]
    exact radd m
  · rw [show ({d,a,e} : MS) = (a ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rade m
  · rw [show ({d,b,a} : MS) = (a ::ₘ b ::ₘ d ::ₘ 0) by decide]
    exact rabd m
  · rw [show ({d,b,b} : MS) = (b ::ₘ b ::ₘ d ::ₘ 0) by decide]
    exact rbbd m
  · rw [show ({d,b,c} : MS) = (b ::ₘ c ::ₘ d ::ₘ 0) by decide]
    exact rbcd m
  · rw [show ({d,b,d} : MS) = (b ::ₘ d ::ₘ d ::ₘ 0) by decide]
    exact rbdd m
  · rw [show ({d,b,e} : MS) = (b ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rbde m
  · rw [show ({d,c,a} : MS) = (a ::ₘ c ::ₘ d ::ₘ 0) by decide]
    exact racd m
  · rw [show ({d,c,b} : MS) = (b ::ₘ c ::ₘ d ::ₘ 0) by decide]
    exact rbcd m
  · rw [show ({d,c,c} : MS) = (c ::ₘ c ::ₘ d ::ₘ 0) by decide]
    exact rccd m
  · rw [show ({d,c,d} : MS) = (c ::ₘ d ::ₘ d ::ₘ 0) by decide]
    exact rcdd m
  · rw [show ({d,c,e} : MS) = (c ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rcde m
  · rw [show ({d,d,a} : MS) = (a ::ₘ d ::ₘ d ::ₘ 0) by decide]
    exact radd m
  · rw [show ({d,d,b} : MS) = (b ::ₘ d ::ₘ d ::ₘ 0) by decide]
    exact rbdd m
  · rw [show ({d,d,c} : MS) = (c ::ₘ d ::ₘ d ::ₘ 0) by decide]
    exact rcdd m
  · rw [show ({d,d,d} : MS) = (d ::ₘ d ::ₘ d ::ₘ 0) by decide]
    rw [rddd, fx,neg_zero]
  · exact rdde m
  · rw [show ({d,e,a} : MS) = (a ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rade m
  · rw [show ({d,e,b} : MS) = (b ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rbde m
  · rw [show ({d,e,c} : MS) = (c ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rcde m
  · rw [show ({d,e,d} : MS) = (d ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rdde m
  · rw [show ({d,e,e} : MS) = (d ::ₘ e ::ₘ e ::ₘ 0) by decide]
    rw [rdee, ex,neg_zero]
  · rw [show ({e,a,a} : MS) = (a ::ₘ a ::ₘ e ::ₘ 0) by decide]
    exact raae m
  · rw [show ({e,a,b} : MS) = (a ::ₘ b ::ₘ e ::ₘ 0) by decide]
    exact rabe m
  · rw [show ({e,a,c} : MS) = (a ::ₘ c ::ₘ e ::ₘ 0) by decide]
    exact race m
  · rw [show ({e,a,d} : MS) = (a ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rade m
  · rw [show ({e,a,e} : MS) = (a ::ₘ e ::ₘ e ::ₘ 0) by decide]
    rw [raee, ex,neg_zero]
  · rw [show ({e,b,a} : MS) = (a ::ₘ b ::ₘ e ::ₘ 0) by decide]
    exact rabe m
  · rw [show ({e,b,b} : MS) = (b ::ₘ b ::ₘ e ::ₘ 0) by decide]
    exact rbbe m
  · rw [show ({e,b,c} : MS) = (b ::ₘ c ::ₘ e ::ₘ 0) by decide]
    exact rbce m
  · rw [show ({e,b,d} : MS) = (b ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rbde m
  · rw [show ({e,b,e} : MS) = (b ::ₘ e ::ₘ e ::ₘ 0) by decide]
    rw [rbee, ex,neg_zero]
  · rw [show ({e,c,a} : MS) = (a ::ₘ c ::ₘ e ::ₘ 0) by decide]
    exact race m
  · rw [show ({e,c,b} : MS) = (b ::ₘ c ::ₘ e ::ₘ 0) by decide]
    exact rbce m
  · rw [show ({e,c,c} : MS) = (c ::ₘ c ::ₘ e ::ₘ 0) by decide]
    exact rcce m
  · rw [show ({e,c,d} : MS) = (c ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rcde m
  · rw [show ({e,c,e} : MS) = (c ::ₘ e ::ₘ e ::ₘ 0) by decide]
    rw [rcee, ex,neg_zero]
  · rw [show ({e,d,a} : MS) = (a ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rade m
  · rw [show ({e,d,b} : MS) = (b ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rbde m
  · rw [show ({e,d,c} : MS) = (c ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rcde m
  · rw [show ({e,d,d} : MS) = (d ::ₘ d ::ₘ e ::ₘ 0) by decide]
    exact rdde m
  · rw [show ({e,d,e} : MS) = (d ::ₘ e ::ₘ e ::ₘ 0) by decide]
    rw [rdee, ex,neg_zero]
  · rw [show ({e,e,a} : MS) = (a ::ₘ e ::ₘ e ::ₘ 0) by decide]
    rw [raee, ex,neg_zero]
  · rw [show ({e,e,b} : MS) = (b ::ₘ e ::ₘ e ::ₘ 0) by decide]
    rw [rbee, ex,neg_zero]
  · rw [show ({e,e,c} : MS) = (c ::ₘ e ::ₘ e ::ₘ 0) by decide]
    rw [rcee, ex,neg_zero]
  · rw [show ({e,e,d} : MS) = (d ::ₘ e ::ₘ e ::ₘ 0) by decide]
    rw [rdee, ex,neg_zero]
  · rw [show ({e,e,e} : MS) = (e ::ₘ e ::ₘ e ::ₘ 0) by decide]
    rw [reee, fx,neg_zero]

end Sect210.Grid
end
end

-- source Local210
section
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
end

-- source Raise210
section
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column
noncomputable section
namespace Sect210
variable {V : Type} {A : Set (P V)} {d k n : ℕ} {f : ℕ → ℕ → P V}
set_option maxHeartbeats 2300000

def shift (x : V) (A : Set (P V)) : Set (P V) := {p | ∃ q ∈ A, p=X x*q}
lemma injX (x : V) {p q : P V} (e : X x*p = X x*q) : p=q := by
  apply MvPolynomial.ext
  intro m
  rw [←coeff_X_mul m x p,←coeff_X_mul m x q,e]

lemma clear (x : V) {p : P V} (h : (X x*p).totalDegree ≤ d+1) : p.totalDegree ≤ d := by
  by_cases q : p=0
  · simp [q]
  · have := deg_of_mulX x q;omega

lemma scaleStep (x : V) {p : P V} (h : Dv A d p) :
    Dv (shift x A) (d+1) (X x*p) := by
  induction h with
  | ax e u => exact .ax ⟨_,e,rfl⟩ ((totalDegree_mul ..).trans (by rw [totalDegree_X];omega))
  | zero => rw [mul_zero];exact .zero
  | add _ _ e f => rw [mul_add]; exact e.add f
  | smul c _ e => rw [mul_smul_comm];exact e.smul c
  | @mulX i p _ hp ih =>
    rw [mul_left_comm]
    exact ih.mulX _ (by rw [mul_left_comm]; exact (totalDegree_mul ..).trans (by rw [totalDegree_X];omega))

lemma desc (x : V) {p : P V} (h : Dv (shift x A) (d+1) p) :
    ∃ q, Dv A d q ∧ p=X x*q := by
  induction h with
  | ax e u =>
    obtain ⟨q,b,rfl⟩ := e
    exact ⟨q,.ax b (clear x u),rfl⟩
  | zero => exact ⟨0,.zero,(mul_zero _).symm⟩
  | add _ _ e f =>
    obtain ⟨q,s,rfl⟩ := e
    obtain ⟨r,t,rfl⟩ := f
    exact ⟨_,s.add t,(mul_add ..).symm⟩
  | smul c _ e =>
    obtain ⟨q,s,rfl⟩ := e
    exact ⟨_,s.smul c,(mul_smul_comm ..).symm⟩
  | mulX i _ h e =>
    obtain ⟨q,s,rfl⟩ := e
    rw [mul_left_comm] at h
    exact ⟨_,s.mulX i (clear x h),mul_left_comm ..⟩

def shifts (x : V) (A : Set (P V)) : ℕ → Set (P V)
 | 0 => A
 | t+1 => shift x (shifts x A t)

theorem raiseIff (x : V) (A : Set (P V)) (d t : ℕ) (p : P V) :
    Dv (shifts x A t) (d+t) (X x^t*p) ↔ Dv A d p := by
  induction t with
  | zero => simp [shifts]
  | succ t ih =>
    rw [shifts,pow_succ',mul_assoc,←Nat.add_assoc,←ih]
    refine ⟨?_,scaleStep x⟩
    intro h
    obtain ⟨u,hu,eq⟩ := desc x h
    rwa [injX x eq]

theorem shiftDegree (x : V) (a : ℕ) (ha : ∀ p ∈ A, p.totalDegree ≤ a) (t : ℕ) :
    ∀ p ∈ shifts x A t, p.totalDegree ≤ a+t := by
  induction t with
  | zero => exact ha
  | succ t ih =>
    intro p hp
    obtain ⟨q,l,rfl⟩ := hp
    exact (totalDegree_mul ..).trans (by have := ih _ l;rw [totalDegree_X];omega)

def Normal (A : Set (P V)) (d : ℕ) (L : Test V) := Kills A d L ∧ L 1=1
def Extends (A : Set (P V)) (d D : ℕ) (L : Test V) :=
  ∃ T : Test V, Kills A D T ∧ ∀ p, p.totalDegree ≤ d → T p = L p
def Obstruct (A : Set (P V)) (d D : ℕ) :=
  ∃ L, Normal A d L ∧ ¬ Extends A d D L

lemma normalIff : (∃ L, Normal A d L) ↔ ¬PC3Refutable A d := by
  constructor
  · rintro ⟨l,h,g⟩ e;exact one_ne_zero (g.symm.trans (h 1 e))
  · intro e
    obtain ⟨_,s,l,b,h⟩ := (stable_iff _ _).mp e
    exact ⟨l,fun _ p => stable_sound s p _ b,h⟩

theorem obstructIff (A : Set (P V)) (d D : ℕ) :
    Obstruct A d D ↔ (¬ PC3Refutable A d) ∧
      ∃ p : P V, p.totalDegree ≤ d ∧ Dv A D p ∧ ¬Dv A d p := by
  constructor
  · rintro ⟨l,n,f⟩
    refine ⟨normalIff.mp ⟨l,n⟩,?_⟩
    by_contra h
    apply f
    apply (extension_iff A D d l).mpr
    exact fun p u v => n.1 _ (by by_contra b; exact h ⟨p,v,u,b⟩)
  · rintro ⟨e,p,low,high,out⟩
    obtain ⟨l,n⟩ := normalIff.mpr e
    obtain ⟨g,ne,u⟩ := Submodule.exists_le_ker_of_notMem (K:=K) (V:=P V)
      (p:=space A d) (v:=p) (show p ∉ space A d from out)
    have v : Kills A d g := fun _ b => u b
    have use (s : Test V) (ns : Normal A d s) (nz : s p ≠ 0) : Obstruct A d D :=
      ⟨s,ns,fun h => nz ((extension_iff A D d s).mp h _ high low)⟩
    by_cases z : l p = 0
    · apply use (g + (1-g 1) • l)
      · refine ⟨?_,?_⟩
        · intro q h; simp only [LinearMap.add_apply,LinearMap.smul_apply,v q h,n.1 q h,smul_zero,add_zero]
        · rw [LinearMap.add_apply,LinearMap.smul_apply,n.2,smul_eq_mul];ring
      · simpa only [LinearMap.add_apply,LinearMap.smul_apply,z,smul_zero,add_zero] using ne
    · exact use l n z

end Sect210
end
end

-- source Family210
section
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
end

-- source Criterion210
section
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column
noncomputable section
namespace Sect210
variable {V : Type} {A : Set (P V)} {d k n : ℕ} {f : ℕ → ℕ → P V}
set_option maxHeartbeats 270000

def below (R : ℕ → Set (P V)) (n : ℕ) : Submodule K (P V) :=
  Submodule.span K {p | ∃ i < n, p ∈ R i}

/-- Group monic rewrite rows, including all allowed monomial multiples, by
    increasing nonconstant leading monomial. The overlap hypothesis is the
    triangular conclusion supplied by bounded S-pair reduction. -/
structure Certificate (A : Set (P V)) (d : ℕ) where
  N : ℕ
  cut : ℕ
  le : cut ≤ N
  R : ℕ → Set (P V)
  obs : ℕ → Test V
  monic : ∀ j < N, ∀ p ∈ R j, obs j p = 1
  tri : ∀ j < N, ∀ i < j, ∀ p ∈ R i, obs j p = 0
  overlap : ∀ j < N, ∀ p ∈ R j, ∀ q ∈ R j, p-q ∈ below R j
  nonconstant : ∀ j < N, obs j 1 = 0
  degree : ∀ j < N, cut ≤ j → ∀ p : P V, p.totalDegree < d → obs j p = 0
  product : ∀ i j, j < cut → ∀ p ∈ R j, X i * p ∈ below R N
  inputs : ∀ p ∈ A, p.totalDegree ≤ d → p ∈ below R N

namespace Certificate
variable (c : Certificate A d)

lemma drop (n : ℕ) (hn : n < c.N) (p : P V) (hp : p ∈ below c.R (n+1))
    (z : c.obs n p = 0) : p ∈ below c.R n := by
  by_cases u : ∃ a, a ∈ c.R n
  · obtain ⟨a,ha⟩ := u
    suffices g : p - (c.obs n p) • a ∈ below c.R n by simpa [z] using g
    clear z
    induction hp using Submodule.span_induction with
    | mem x e =>
      obtain ⟨j,lt,h⟩ := e
      by_cases b : j=n
      · subst j; rw [c.monic _ hn x h,one_smul];exact c.overlap _ hn _ h _ ha
      · have l : j<n := by omega
        rw [c.tri _ hn _ l x h,zero_smul,sub_zero]
        exact Submodule.subset_span ⟨j,l,h⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add,add_smul,add_sub_add_comm];exact (below c.R n).add_mem hx hy
    | smul r x _ hx =>
      rw [map_smul,smul_assoc r (c.obs n x) a]
      simpa only [smul_sub] using (below c.R n).smul_mem r hx
  · unfold below at hp ⊢
    refine Submodule.span_mono ?_ hp
    rintro x ⟨j,hj,b⟩
    refine ⟨j,?_,b⟩
    by_contra e
    have : j=n := by omega
    subst j;exact u ⟨x,b⟩

lemma descend (m n : ℕ) (hm : m ≤ n) (hn : n ≤ c.N)
    (p : P V) (hp : p ∈ below c.R n) (z : ∀ j < n, m ≤ j → c.obs j p = 0) :
    p ∈ below c.R m := by
  induction n with
  | zero => rwa [show m=0 by omega]
  | succ n ih =>
    by_cases l : m=n+1
    · rwa [l]
    exact ih (by omega) (by omega) (c.drop n (by omega) _ hp (z n (by omega) (by omega)))
      (fun j hj => z j (by omega))

lemma closed (i : V) (p : P V) (e : p ∈ below c.R c.N) (b : (X i*p).totalDegree ≤ d) :
    X i*p ∈ below c.R c.N := by
  by_cases z : p=0
  · simp [z]
  have deg : p.totalDegree < d := (deg_of_mulX i z).trans b
  have low := c.descend c.cut c.N c.le le_rfl p e (fun j h l => c.degree _ h l _ deg)
  clear e b z deg
  induction low using Submodule.span_induction with
  | mem x a =>
    obtain ⟨j,hj,t⟩ := a
    exact c.product _ _ hj x t
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add];exact (below c.R c.N).add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm];exact (below c.R c.N).smul_mem r hx

theorem sound (cert : Certificate A d) : ¬PC3Refutable A d := by
  have inside (p : P V) (h : Dv A d p) : p ∈ below cert.R cert.N := by
    induction h with
    | ax hp hd => exact cert.inputs _ hp hd
    | zero => exact (below cert.R cert.N).zero_mem
    | add _ _ e f => exact (below cert.R cert.N).add_mem e f
    | smul r _ e => exact (below cert.R cert.N).smul_mem r e
    | mulX i _ b h => exact cert.closed i _ h b
  intro bad
  have q := cert.descend 0 cert.N (by omega) le_rfl 1 (inside 1 bad)
    (fun j h _ => cert.nonconstant _ h)
  have z : (1 : P V) = 0 := by
    simp [below] at q
  exact one_ne_zero z
end Certificate

lemma affineCross {U : Type} (v : V → P U) (hv : ∀ i, (v i).totalDegree ≤ 1) (p : P V) :
    (aeval v p).totalDegree ≤ p.totalDegree := by
  apply support_sum (fun t => (aeval v t).totalDegree ≤ p.totalDegree)
    (by simp) (by
      intro a b ha hb; rw [map_add]; exact (totalDegree_add ..).trans (max_le ha hb)) p
  rintro a ha ⟨m,c,rfl⟩
  refine le_trans ?_ ha
  apply induction_on_monomial (motive := fun t : P V => (aeval v t).totalDegree ≤ t.totalDegree)
  · intro b; simp
  · intro t i ih
    by_cases ht : t = 0
    · simp [ht]
    rw [mul_comm t,map_mul,aeval_X]
    exact (totalDegree_mul ..).trans (by have := hv i; have := deg_of_mulX i ht; omega)

/-- Set any selected variables to zero, and rename the rest. -/
theorem specialize {U : Type} (x : V → P U) (hx : ∀ i, x i = 0 ∨ ∃ j, x i = X j)
    {p : P V} (h : Dv A d p) : Dv (aeval x '' A) d (aeval x p) := by
  have low (i) : Low (x i) := by
    rcases hx i with e|⟨j,e⟩ <;> unfold Low <;> simp [e]
  induction h with
  | ax e z => exact .ax ⟨_,e,rfl⟩ ((affineCross x low _).trans z)
  | zero => rw [map_zero];exact .zero
  | add _ _ u v => rw [map_add];exact u.add v
  | smul r _ u => rw [map_smul];exact u.smul r
  | @mulX i p _ h ih =>
    have limit := (affineCross x low _).trans h
    rw [map_mul,aeval_X] at limit ⊢
    rcases hx i with e | ⟨j,e⟩
    · rw [e,zero_mul];exact .zero
    · rw [e] at limit ⊢;exact ih.mulX _ limit

def pin (n : ℕ) (v : Fin (n+1)) : P (Fin n) :=
  if h : v.val<n then X ⟨v.val,h⟩ else 0
def pinned115 := aeval (pin 55) '' color3System (genMycielski 11 5)

theorem fromCertificate (c : Certificate pinned115 6) :
    ¬PC3Refutable (color3System (genMycielski 11 5)) 6 := by
  intro h
  have q := specialize (pin 55) (by intro i;unfold pin;split;exact Or.inr ⟨_,rfl⟩;exact Or.inl rfl) h
  rw [map_one] at q
  exact c.sound q

end Sect210
end
end

-- source Transfer210
section
open MvPolynomial PEqualNP.ProofComplexity
open Research209
namespace Sect210
private def col (i : ℕ) := if i < 11 then i else (i-11)%2
private lemma cb (i : ℕ) : col i < 11 := by unfold col; split <;> omega
private lemma step11 {k i : ℕ} (hk : 11 ≤ k) (odd : k%2=1) (hi : i<k) :
    cycleAdj 11 (col i) (col ((i+1)%k)) := by
  by_cases h : i+1<k
  · rw [Nat.mod_eq_of_lt h]
    unfold cycleAdj col
    split_ifs <;> omega
  · rw [show i+1=k by omega,Nat.mod_self]
    by_cases small : i < 11
    · rw [show i = 10 by omega]; exact Or.inl (by decide)
    · unfold cycleAdj col; split_ifs <;> omega

private lemma fold11 {k i j : ℕ} (hk : 11 ≤ k) (odd : k%2=1) (hi : i<k) (hj : j<k)
    (e : cycleAdj k i j) : cycleAdj 11 (col i) (col j) := by
  rcases e with h|h
  · rw [← h];exact step11 hk odd hi
  · rw [← h];exact Or.symm (step11 hk odd hj)

set_option maxHeartbeats 1500000
theorem map115 (k r : ℕ) (hk : 11 ≤ k) (odd : k%2=1) (hr : 5 ≤ r) :
    ∃ φ : Fin (r*k+1) → Fin (5*11+1), ∀ u v, (genMycielski k r).Adj u v →
       (genMycielski 11 5).Adj (φ u) (φ v) := by
  have pos : 0 < k := by omega
  let ht (u : Fin (r*k+1)) := u.val/k+5-r
  have hb (u : Fin (r*k+1)) (h : u.val<r*k) : ht u < 5 := by
    have := (Nat.div_lt_iff_lt_mul pos).mpr h
    unfold ht; omega
  let num (u : Fin (r*k+1)) := if u.val < r*k then 11*ht u+col (u.val%k) else 55
  let φ (u : Fin (r*k+1)) : Fin (5*11+1) := ⟨num u, by
    unfold num
    split
    · rename_i p; have := hb u p;have := cb (u.val%k); omega
    · decide⟩
  have bot (u : Fin (r*k+1)) (h : u.val < r*k) : (φ u).val < 55 ∧ (φ u).val/11 = ht u ∧
      (φ u).val%11 = col (u.val%k) := by
    change num u < 55 ∧ num u/11 = ht u ∧ num u%11 = col (u.val%k)
    rw [show num u = 11*ht u+col (u.val%k) from ite_eq_left h]
    have := hb u h;have := cb (u.val%k);omega
  have ap (u : Fin (r*k+1)) (h : u.val=r*k) : (φ u).val=55 := by
    change num u = 55;unfold num;rw [h,ite_eq_right (by omega)]
  have grid (u v : Fin (r*k+1)) (hu : u.val<r*k) (hv : v.val<r*k)
      (c : cycleAdj k (u.val%k) (v.val%k))
      (pair : (ht u = 0 ∧ ht v = 0) ∨ ht u+1 = ht v ∨ ht v+1 = ht u) :
      (genMycielski 11 5).Adj (φ u) (φ v) := by
    obtain ⟨p,q,s⟩ := bot u hu
    obtain ⟨x,y,z⟩ := bot v hv
    have a := fold11 hk odd (Nat.mod_lt _ pos) (Nat.mod_lt _ pos) c
    rw [← s,← z] at a
    refine ⟨?_,?_⟩
    · intro eq; rw [eq] at a; unfold cycleAdj at a; omega
    rcases pair with h|h
    · have m : (φ u).val < 11 := by omega
      have n : (φ v).val < 11 := by omega
      rw [Nat.mod_eq_of_lt m,Nat.mod_eq_of_lt n] at a
      exact Or.inl ⟨m,n,a⟩
    · exact Or.inr (Or.inl ⟨p,x,by rw [q,y];exact h,a⟩)
  have spoke (u v : Fin (r*k+1)) (h : u.val=r*k) (v1 : v.val<r*k)
      (v2 : v.val/k+1=r) : (genMycielski 11 5).Adj (φ u) (φ v) := by
    have a := ap u h
    obtain ⟨b,c,_⟩ := bot v v1
    refine ⟨fun h => (ne_of_lt b) ((congrArg Fin.val h).symm.trans a),
      Or.inr (Or.inr (Or.inl ⟨a,b,?_⟩))⟩
    rw [c];unfold ht;omega
  refine ⟨φ,?_⟩
  rintro u v ⟨_,h⟩
  rcases h with ⟨p,q,t⟩|⟨p,q,s,t⟩|⟨p,q,t⟩|⟨p,q,t⟩
  · have a := Nat.mul_le_mul_right k (show 1≤r by omega)
    rw [one_mul] at a
    apply grid u v (by omega) (by omega)
    · rw [Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt q];exact t
    · unfold ht;rw [Nat.div_eq_of_lt p,Nat.div_eq_of_lt q];omega
  · exact grid u v p q t (by unfold ht;omega)
  · exact spoke u v p q t
  · exact (spoke v u p q t).symm


/-- Finite check at (11,5), followed by a homomorphism for every longer odd
    cycle and every higher layer count. -/
theorem sevenFamily (c : Certificate pinned115 6)
    (k r : ℕ) (hk : 11 ≤ k) (odd : k%2=1) (hr : 5 ≤ r) :
    ¬ PC3Refutable (color3System (genMycielski k r)) 6 := by
  obtain ⟨φ,e⟩ := map115 k r hk odd hr
  intro h
  have m := collapse _ _ φ e h
  rw [map_one] at m
  exact fromCertificate c m

theorem exactFive (c : Certificate pinned115 6)
    (k : ℕ) (hk : 11 ≤ k) (odd : k%2=1) :
    PC3Refutable (color3System (genMycielski k 5)) 7 ∧
    ¬PC3Refutable (color3System (genMycielski k 5)) 6 :=
  ⟨gm5 k (by omega) odd, sevenFamily c k 5 hk odd (by decide)⟩

theorem exactNine (low : ¬PC3Refutable (color3System (genMycielski 9 4)) 5)
    (high : PC3Refutable (color3System (genMycielski 9 5)) 6) :
    PC3Refutable (color3System (genMycielski 9 5)) 6 ∧
    ¬ PC3Refutable (color3System (genMycielski 9 5)) 5 :=
  ⟨high,six_family low 9 5 (by decide) (by decide) (by decide)⟩

def Barrier {V : Type} (A : Set (P V)) (d D : ℕ) :=
  (∃ L, Normal A d L) ∧ (∀ L, Normal A d L → ¬Extends A d D L)

theorem barrier {V : Type} {A : Set (P V)} {d D : ℕ}
    (low : ¬PC3Refutable A d) (high : PC3Refutable A D) : Barrier A d D := by
  refine ⟨normalIff.mpr low,?_⟩
  rintro L n ⟨T,h,g⟩
  have a := h 1 high
  rw [g _ (by simp),n.2] at a
  exact one_ne_zero a

theorem fiveToSeven (low : ¬PC3Refutable (color3System (genMycielski 9 4)) 5)
    (k : ℕ) (hk : 9 ≤ k) (odd : k%2=1) : Barrier (color3System (genMycielski k 5)) 5 7 :=
  barrier (six_family low k 5 hk odd (by decide)) (gm5 k (by omega) odd)

theorem sixToSeven (c : Certificate pinned115 6)
    (k : ℕ) (hk : 11 ≤ k) (odd : k%2=1) : Barrier (color3System (genMycielski k 5)) 6 7 :=
  barrier (exactFive c k hk odd).2 (exactFive c k hk odd).1

theorem allBarriers (c : Certificate pinned115 6)
    (k r : ℕ) (hk : 11 ≤ k) (odd : k%2=1) (hr : 5 ≤ r) :
    Barrier (color3System (genMycielski k r)) 6 (4*r+1) :=
  barrier (sevenFamily c k r hk odd hr) (allLayers k r (by omega) odd (by omega))

theorem fromFour (k r : ℕ) (hk : 7 ≤ k) (odd : k%2=1) (hr : 3 ≤ r) :
    Barrier (color3System (genMycielski k r)) 4 (4*r+1) :=
  barrier (Section208.layered k r hk odd hr).2 (allLayers k r (by omega) odd (by omega))
end Sect210
end

-- source Lift210
section
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column
noncomputable section
namespace Sect210
variable {V : Type} {A : Set (P V)} {d k n : ℕ} {f : ℕ → ℕ → P V}
set_option maxHeartbeats 2300000

variable {U : Type}

/-- The strict degree bound is preserved when variables are replaced by
    linear forms and each input has an actual derivation. -/
theorem realize {F₀ : Set (P U)} (x : U → P V) (hx : ∀ i, Low (x i))
    (source : ∀ p ∈ F₀, Dv A d (aeval x p)) {p : P U} (h : Dv F₀ d p) :
    Dv A d (aeval x p) := by
  induction h with
  | ax e _ => exact source _ e
  | zero => rw [map_zero];exact .zero
  | add _ _ u v => rw [map_add];exact u.add v
  | smul r _ u => rw [map_smul];exact u.smul r
  | @mulX i p _ h ih =>
    rw [map_mul,aeval_X]
    by_cases z : p=0
    · rw [z,map_zero,mul_zero];exact .zero
    · have l := deg_of_mulX i z
      have a := affineCross x hx p
      exact times ih _ ((Nat.add_le_add (hx i) a).trans (by omega))

def center (n : ℕ) (i : Fin n) : P (Fin (n+1)) := X i.castSucc-X (Fin.last n)

lemma centerX (n : ℕ) (v : Fin (n+1)) :
    aeval (center n) (pin n v) = X v-X (Fin.last n) := by
  unfold pin
  split
  · rw [aeval_X];rfl
  · have eq : v=Fin.last n := by apply Fin.ext;simp;omega
    rw [map_zero,eq,sub_self]

theorem pinnedIff (G : SimpleGraph (Fin (n+1))) (hd : 3 ≤ d) :
    PC3Refutable (aeval (pin n) '' color3System G) d ↔ PC3Refutable (color3System G) d := by
  constructor
  · intro h
    have inp : ∀ p ∈ aeval (pin n) '' color3System G, Dv (color3System G) d (aeval (center n) p) := by
      rintro _ ⟨p,eq,rfl⟩
      rcases eq with ⟨i,rfl⟩|⟨i,j,e,rfl⟩
      · rw [map_sub,map_pow,aeval_X,map_sub,map_pow,centerX]
        exact diffD G _ _ hd
      · simp only [map_sub,map_pow,map_one,aeval_X,centerX,sub_sub_sub_cancel_right]
        exact edgeD G e (by omega)
    have q := realize (center n) (fun _ => subdeg ..) inp h
    rwa [map_one] at q
  · intro h
    have q := specialize (pin n) (by intro i;unfold pin;split;exact Or.inr ⟨_,rfl⟩;exact Or.inl rfl) h
    rwa [map_one] at q

def pinned95 := aeval (pin 45) '' color3System (genMycielski 9 5)
theorem nineFromCentered (high : PC3Refutable pinned95 6) :
    PC3Refutable (color3System (genMycielski 9 5)) 6 :=
  (pinnedIff (n:=45) _ (by decide)).mp high

theorem threshold (prior : ¬PC3Refutable (color3System (genMycielski 9 4)) 5)
    (short : PC3Refutable pinned95 6) (long : Certificate pinned115 6) :
    Barrier (color3System (genMycielski 9 5)) 5 6 ∧
    ∀ k : ℕ, 11 ≤ k → k%2=1 → Barrier (color3System (genMycielski k 5)) 6 7 := by
  exact ⟨barrier (exactNine prior (nineFromCentered short)).2 (nineFromCentered short),sixToSeven long⟩
end Sect210
end
end

-- source Height210
section
open MvPolynomial PEqualNP.ProofComplexity Research209
namespace Sect210
set_option maxHeartbeats 1200000
lemma nextDistinct {k : ℕ} (hk : 3 ≤ k) {i : ℕ} (hi : i<k) : (i+1)%k ≠ i := by
  by_cases h : i+1<k
  · rw [Nat.mod_eq_of_lt h];omega
  · rw [show i+1=k by omega,Nat.mod_self];omega

/-- Any number of lowest levels may be collapsed to the ground cycle. -/
theorem heightMap (k r s : ℕ) (hk : 3 ≤ k) (hs : 1 ≤ s) (hr : s ≤ r) :
    ∃ φ : Fin (r*k+1) → Fin (s*k+1), ∀ u v, (genMycielski k r).Adj u v →
      (genMycielski k s).Adj (φ u) (φ v) := by
  have pos : 0 < k := by omega
  let ht (u : Fin (r*k+1)) := u.val/k+s-r
  have hb (u : Fin (r*k+1)) (h : u.val<r*k) : ht u < s := by
    have := (Nat.div_lt_iff_lt_mul pos).mpr h
    unfold ht; omega
  have lim (u : Fin (r*k+1)) (h : u.val<r*k) : ht u*k+u.val%k < s*k := by
    have a := Nat.mul_le_mul_right k (hb u h)
    rw [Nat.succ_mul] at a
    have := Nat.mod_lt u.val pos;omega
  let num (u : Fin (r*k+1)) := if u.val<r*k then ht u*k+u.val%k else s*k
  let φ (u : Fin (r*k+1)) : Fin (s*k+1) := ⟨num u, by
    unfold num;split
    · rename_i p;exact Nat.lt_succ_of_lt (lim u p)
    · exact Nat.lt_succ_self _⟩
  have bot (u : Fin (r*k+1)) (h : u.val < r*k) : (φ u).val < s*k ∧ (φ u).val/k = ht u ∧
      (φ u).val%k = u.val%k := by
    change num u < s*k ∧ num u/k = ht u ∧ num u%k = u.val%k
    rw [show num u = ht u*k+u.val%k from ite_eq_left h]
    refine ⟨lim u h,?_,by simp⟩
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt (Nat.mod_lt _ pos),zero_add]
  have ap (u : Fin (r*k+1)) (h : u.val=r*k) : (φ u).val=s*k := by
    change num u = s*k;unfold num;rw [h,ite_eq_right (by omega)]
  have grid (u v : Fin (r*k+1)) (hu : u.val<r*k) (hv : v.val<r*k)
      (c : cycleAdj k (u.val%k) (v.val%k))
      (pair : (ht u = 0 ∧ ht v = 0) ∨ ht u+1 = ht v ∨ ht v+1 = ht u) :
      (genMycielski k s).Adj (φ u) (φ v) := by
    obtain ⟨p,q,w⟩ := bot u hu
    obtain ⟨x,y,z⟩ := bot v hv
    rw [← w,← z] at c
    refine ⟨?_,?_⟩
    · intro eq; rw [eq] at c
      exact c.elim (nextDistinct hk (Nat.mod_lt _ pos)) (nextDistinct hk (Nat.mod_lt _ pos))
    rcases pair with h|h
    · have m := (Nat.div_lt_iff_lt_mul pos).mp (show (φ u).val/k<1 by omega)
      have n := (Nat.div_lt_iff_lt_mul pos).mp (show (φ v).val/k<1 by omega)
      rw [one_mul] at m n
      rw [Nat.mod_eq_of_lt m,Nat.mod_eq_of_lt n] at c
      exact Or.inl ⟨m,n,c⟩
    · exact Or.inr (Or.inl ⟨p,x,by rw [q,y];exact h,c⟩)
  have spoke (u v : Fin (r*k+1)) (h : u.val=r*k) (v1 : v.val<r*k)
      (v2 : v.val/k+1=r) : (genMycielski k s).Adj (φ u) (φ v) := by
    have a := ap u h
    obtain ⟨b,c,_⟩ := bot v v1
    refine ⟨fun h => (ne_of_lt b) ((congrArg Fin.val h).symm.trans a),
      Or.inr (Or.inr (Or.inl ⟨a,b,?_⟩))⟩
    rw [c];unfold ht;omega
  refine ⟨φ,?_⟩
  rintro u v ⟨_,h⟩
  rcases h with ⟨p,q,t⟩|⟨p,q,w,t⟩|⟨p,q,t⟩|⟨p,q,t⟩
  · have a := Nat.mul_le_mul_right k (show 1≤r by omega)
    rw [one_mul] at a
    apply grid u v (by omega) (by omega)
    · rw [Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt q];exact t
    · unfold ht;rw [Nat.div_eq_of_lt p,Nat.div_eq_of_lt q];omega
  · exact grid u v p q t (by unfold ht;omega)
  · exact spoke u v p q t
  · exact (spoke v u p q t).symm

theorem heightMono (k r s d : ℕ) (hk : 3 ≤ k) (hs : 1 ≤ s) (hr : s ≤ r)
    (ref : PC3Refutable (color3System (genMycielski k r)) d) :
    PC3Refutable (color3System (genMycielski k s)) d := by
  obtain ⟨φ,e⟩ := heightMap k r s hk hs hr
  have m := collapse _ _ φ e ref
  rwa [map_one] at m

def budget : ℕ → ℕ
  | 0 => 1
  | r+1 => budget r+4

theorem budgetFormula (r : ℕ) : budget r = 4*r+1 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [budget,ih]; omega

theorem recursiveUpper (k r : ℕ) (hk : 3 ≤ k) (odd : k%2=1) (hr : 1 ≤ r) :
    PC3Refutable (color3System (genMycielski k r)) (budget r) := by
  rw [budgetFormula];exact allLayers _ _ hk odd hr
end Sect210
end

-- source Audit210
section
open Sect210
#check build
#print axioms build
#check vanish
#print axioms vanish
#check columnPair
#print axioms columnPair
#check cubicAll
#print axioms cubicAll
#check force5
#print axioms force5
#check fiveWalk
#print axioms fiveWalk
#check gm5
#print axioms gm5
#check gm115
#print axioms gm115
#check Grid.localUpper
#print axioms Grid.localUpper
#check Grid.stableTests
#print axioms Grid.stableTests
#check Grid.witnessKills
#print axioms Grid.witnessKills
#check Grid.normWitness
#print axioms Grid.normWitness
#check Grid.detects
#print axioms Grid.detects
#check Grid.localLower
#print axioms Grid.localLower
#check Grid.exactLocal
#print axioms Grid.exactLocal
#check turnUnit
#print axioms turnUnit
#check moveEdge
#print axioms moveEdge
#check pairRec
#print axioms pairRec
#check walkUpper
#print axioms walkUpper
#check allLayers
#print axioms allLayers
#check raiseIff
#print axioms raiseIff
#check obstructIff
#print axioms obstructIff
#check Grid.modelAll
#print axioms Grid.modelAll
#check Grid.exactRaised
#print axioms Grid.exactRaised
#check Grid.gap
#print axioms Grid.gap
#check Grid.everyOrder
#print axioms Grid.everyOrder
#check Certificate.sound
#print axioms Certificate.sound
#check specialize
#print axioms specialize
#check fromCertificate
#print axioms fromCertificate
#check map115
#print axioms map115
#check sevenFamily
#print axioms sevenFamily
#check exactFive
#print axioms exactFive
#check exactNine
#print axioms exactNine
#check barrier
#print axioms barrier
#check fiveToSeven
#print axioms fiveToSeven
#check sixToSeven
#print axioms sixToSeven
#check allBarriers
#print axioms allBarriers
#check fromFour
#print axioms fromFour
#check realize
#print axioms realize
#check pinnedIff
#print axioms pinnedIff
#check nineFromCentered
#print axioms nineFromCentered
#check threshold
#print axioms threshold
#check heightMap
#print axioms heightMap
#check heightMono
#print axioms heightMono
#check budgetFormula
#print axioms budgetFormula
#check recursiveUpper
#print axioms recursiveUpper
end

-- source Upper211
section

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

end

-- source Cycle211
section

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

end

-- source Bridge211
section

/-! Section 211. Exact five-pair criterion for degree seven. -/
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210
noncomputable section
namespace Sect211
set_option maxHeartbeats 1700000
variable {V : Type} {A : Set (P V)} {d b t h : ℕ} {w x y q p : P V}
  {S R Y : List (P V)} {L : Test V} 

variable {j k r m : ℕ} {a : ℕ → P V} {g g' : ℕ → Groups V}

lemma equalSum (v : ∀ y ∈ S, Dv A d (w*(y-x))) :
    Dv A d (w*el S 1 - C (S.length:K)*(w*x)) := by
  induction S with
  | nil => simp [el]; exact .zero
  | cons y S ih =>
    have r := ih (fun y hy => v y (List.mem_cons_of_mem _ hy))
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,map_add,map_one,el,el0]
    convert r.add (v y (by simp)) using 1; ring

lemma equalDrop (s : Signs A d S) (zrow : Dv A d (w*el S 1))
    (blk : Block A d w S 1) (nz : (S.length : K) ≠ 0)
    (bd : w.totalDegree+2 ≤ d) : Dv A d w := by
  classical
  cases S with
  | nil => simp at nz
  | cons x T =>
    have v : ∀ y ∈ x::T, Dv A d (w*(y-x)) := by
      intro y m'
      rcases List.mem_cons.mp m' with rfl|my
      · rw [sub_self,mul_zero];exact .zero
      have u : (x::T).Perm (y::x::T.erase y) :=
        ((List.perm_cons_erase my).cons x).trans (List.Perm.swap ..)
      simpa only [mul_one] using blk _ (.step u (.nil _))
    have z := minus zrow (equalSum v)
    rw [sub_sub_cancel] at z
    have t' := cmul ((↑(x::T).length:K)⁻¹) z
    rw [← mul_assoc,← map_mul,inv_mul_cancel₀ nz,map_one,one_mul] at t'
    obtain ⟨lx,hx⟩ := s x (by simp)
    have f := times t' x ((Nat.add_le_add lx (bmul le_rfl lx)).trans (by omega))
    have y' := times hx w ((Nat.add_le_add le_rfl (hh lx)).trans bd)
    convert minus f y' using 1;unfold H;ring

/-- One step of descent when the number of unused letters is a unit. -/
theorem descend (s : Signs A d S) (pa : Pair S j p) (len : S.length=2*j+m)
    (zrow : Dv A d (w*el S 1)) (bd : w.totalDegree+j+2 ≤ d)
    (nz : (m:K) ≠ 0) (blk : Block A d w S (j+1)) : Dv A d (w*p) := by
  induction pa generalizing w with
  | nil B =>
    rw [mul_one]
    apply equalDrop s zrow blk _ (by omega)
    simpa only [len,mul_zero,zero_add] using nz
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
    refine ih sd (by omega) ?_ (by omega) ?_
    · have v' := times zrow (x-y) ((Nat.add_le_add lo (bmul le_rfl (elDeg s 1))).trans (by omega))
      rw [elPerm seq,el1] at v'
      have u := times (minus hx hy) w
        ((Nat.add_le_add le_rfl ((totalDegree_sub ..).trans (max_le (hh lx) (hh ly)))).trans (by omega))
      convert minus v' u using 1;unfold H;ring
    · intro q pq;rw [mul_assoc];exact blk _ (.step seq pq)

theorem sixCriterion (st : Strip A 7 k 6 a g g') (ok : k%2=1) :
    PC3Refutable A 7 ↔ ∀ i, Block A 7 1 (cycle a g i) 5 := by
  constructor
  · intro ref i p pa
    obtain ⟨_,fp⟩ := exprPair (List.Subset.refl _) pa (fun _ => 0)
    have l := fp.deg (st.signs i)
    rw [mul_comm];exact times (show Dv A 7 1 from ref) p (by simp;omega)
  · intro hi
    have mid (i : ℕ) : Block A 7 1 (cycle a g i) 4 := by
      intro p pa
      exact descend (m:=5) (st.signs i) pa (by rw [cycle,List.length_cons,st.len])
        (st.rows ok i 1 (by decide) (by decide)) (by simp) (by decide) (hi i)
    apply st.short (j:=2) ok (by decide)
    intro i p pa
    exact descend (m:=7) (st.signs i) pa (by rw [cycle,List.length_cons,st.len])
      (st.rows ok i 1 (by decide) (by decide)) (by simp) (by decide) (mid i)

/-- Existence of a separating test on a product of FIVE disjoint differences
    is necessary and sufficient for the whole-graph lower bound. -/
theorem sixDual (st : Strip A 7 k 6 a g g') (ok : k%2=1) :
    (¬ PC3Refutable A 7) ↔
      ∃ (i : ℕ) (p : P V) (L : Test V), Pair (cycle a g i) 5 p ∧ Kills A 7 L ∧ L p = 1 := by
  constructor
  · intro nr
    by_contra h'
    apply nr
    apply (sixCriterion st ok).mpr
    intro i p pa
    rw [one_mul]
    by_contra no
    let E := space A 7
    obtain ⟨L,v,gp⟩ := LinearMap.exists_extend_of_notMem (K:=K) (V:=P V) (p:=E)
      (v:=p) (V':=K) (0 : E →ₗ[K] K) (show p ∉ E from no) 1
    exact h' ⟨i,p,L,pa,fun _ hp => DFunLike.congr_fun v ⟨_,hp⟩,gp⟩
  · rintro ⟨i,p,L,pa,kill,val⟩ ref
    have z := kill _ ((sixCriterion st ok).mp ref i p pa)
    rw [one_mul,val] at z
    exact one_ne_zero z

theorem target (k : ℕ) (hk : 3 ≤ k) (ok : k%2=1) :
    let A := color3System (genMycielski k 6)
    ∃ (a : ℕ → P (Fin (6*k+1))) (g g' : ℕ → Groups (Fin (6*k+1))),
      Strip A 7 k 6 a g g' ∧
      ((¬ PC3Refutable A 7) ↔ ∃ (i : ℕ) (p : P (Fin (6*k+1))) (L : Test (Fin (6*k+1))),
        Pair (cycle a g i) 5 p ∧ Kills A 7 L ∧ L p = 1) := by
  dsimp only
  obtain ⟨_,u,v⟩ := build k 5 7 hk (by decide)
  have t' := walkStrip u v
  exact ⟨_,_,_,t',sixDual t' ok⟩

#check descend
#print axioms descend
#check sixCriterion
#print axioms sixCriterion
#check sixDual
#print axioms sixDual
#check target
#print axioms target

end Sect211
end

end

-- source Steps212
section

/-! Section 212. Exact single-step test for extension of all lower moments,
    and finite certificates giving a degree filtration. -/
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211
noncomputable section
namespace Sect212
set_option maxHeartbeats 1200000
variable {V : Type} {F : Set (P V)} {d D : ℕ} {p : P V}

/-- One simultaneous multiplication layer. Crucially, the argument of 'timesX'
    must already be available at budget d, with no use of the new layer. -/
inductive Sweep (F : Set (P V)) (d : ℕ) : P V → Prop where
  | old {p : P V} : Dv F d p → Sweep F d p
  | input {p : P V} : p ∈ F → p.totalDegree ≤ d+1 → Sweep F d p
  | timesX (i : V) {p : P V} : Dv F d p → (X i*p).totalDegree ≤ d+1 → Sweep F d (X i*p)
  | sum {p q : P V} : Sweep F d p → Sweep F d q → Sweep F d (p+q)
  | scale (a : K) {p : P V} : Sweep F d p → Sweep F d (a • p)

lemma raiseBudget (h : Dv F d p) (le : d ≤ D) : Dv F D p := by
  induction h with
  | ax m t => exact .ax m (t.trans le)
  | zero => exact .zero
  | add _ _ a b => exact a.add b
  | smul r _ a => exact a.smul r
  | mulX i _ t a => exact a.mulX i (t.trans le)

lemma swept (h : Sweep F d p) : Dv F (d+1) p := by
  induction h with
  | old a => exact raiseBudget a (by omega)
  | input m t => exact .ax m t
  | timesX i a t => exact (raiseBudget a (Nat.le_succ d)).mulX i t
  | sum _ _ a b => exact a.add b
  | scale r _ a => exact a.smul r

def FlatStep (F : Set (P V)) (d : ℕ) : Prop :=
  ∀ p, Sweep F d p → p.totalDegree ≤ d → Dv F d p

theorem sweepClosed (h : FlatStep F d) (g : Dv F (d+1) p) : Sweep F d p := by
  induction g with
  | ax m t => exact .input m t
  | zero => exact .old .zero
  | add _ _ a b => exact .sum a b
  | smul r _ a => exact .scale r a
  | @mulX i q _ t ih =>
    by_cases z : q=0
    · rw [z,mul_zero];exact .old .zero
    have u := deg_of_mulX i z
    exact .timesX i (h q ih (by omega)) t

/-- Failure to extend *some* test can be witnessed by one multiplication layer.
    This does not replace the test-specific obstruction by a single layer. -/
theorem sweepIff (F : Set (P V)) (d : ℕ) :
    (∀ L : Test V, Kills F d L → ∃ T : Test V, Kills F (d+1) T ∧
        ∀ p : P V, p.totalDegree ≤ d → T p=L p) ↔ FlatStep F d := by
  rw [all_extend_iff]
  exact ⟨fun a p b c => a p (swept b) c,fun a p b c => a p (sweepClosed a b) c⟩

theorem flatLower (h : FlatStep F d) (n : ¬ PC3Refutable F d) :
    ¬ PC3Refutable F (d+1) :=
  fun u => n (h 1 (sweepClosed h u) (by simp))

theorem diagonalFlat (r : ℕ) (hr : 1 ≤ r)
    (h : FlatStep (color3System (genMycielski (2*r+1) r)) r)
    (n : ¬ PC3Refutable (color3System (genMycielski (2*r+1) r)) r) :
    ¬ PC3Refutable (color3System (genMycielski (2*r+1) r)) (r+1) ∧
    PC3Refutable (color3System (genMycielski (2*r+1) r)) (r+2) :=
  ⟨flatLower h n,allLayers _ _ (by omega) (by omega) hr⟩

/-- A machine-independent interface for certificates in a filtered row space.
    All finite checks (inclusion, overlap cancellation and ranks) are separate. -/
structure FilterRows (F : Set (P V)) (D : ℕ) (W : Submodule K (P V)) : Prop where
  inputs : ∀ q ∈ F, q.totalDegree ≤ D → q ∈ W
  times : ∀ (i : V) (q : P V), q ∈ W → (X i*q).totalDegree ≤ D → X i*q ∈ W
  low : ∀ (j : ℕ), j < D → ∀ q : P V, q ∈ W → q.totalDegree ≤ j → Dv F j q

lemma FilterRows.sound {W : Submodule K (P V)}
    (f : FilterRows F D W) (h : Dv F D p) : p ∈ W := by
  induction h with
  | ax a b => exact f.inputs _ a b
  | zero => exact W.zero_mem
  | add _ _ a b => exact W.add_mem a b
  | smul r _ a => exact W.smul_mem r a
  | mulX i _ b a => exact f.times i _ a b

theorem filteredExtension {W : Submodule K (P V)} (h : FilterRows F D W) (lt : d < D)
    {L : Test V} (l : Kills F d L) :
    ∃ T : Test V, Kills F D T ∧ ∀ p : P V, p.totalDegree ≤ d → T p=L p := by
  apply (extension_iff F D d L).mpr
  exact fun q g e => l q (h.low d lt q (h.sound g) e)

/-- Every test annihilating a degree-D row family also kills dynamic PC. -/
theorem filteredDual {W : Submodule K (P V)} (h : FilterRows F D W)
    {L : Test V} (l : ∀ q ∈ W, L q=0) : Kills F D L :=
  fun q g => l q (h.sound g)

#check sweepIff
#print axioms sweepIff
#check diagonalFlat
#print axioms diagonalFlat
#check filteredExtension
#print axioms filteredExtension
#check filteredDual
#print axioms filteredDual
end Sect212
end
end

-- source Results212
section
/-! Section 212. Reduction of full graph targets and the augmented sign system. -/
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211
noncomputable section
namespace Sect212
set_option maxHeartbeats 1600000
variable {V : Type} {A : Set (P V)} {d b j k r t m : ℕ} {w x p : P V}
  {S : List (P V)} {a : ℕ → P V} {g g' : ℕ → Groups V}

/-- The cubic Frobenius on a repeated elementary-symmetric list. -/
lemma triple (u : K) (T : List K) (i : ℕ) :
    el (u::u::u::T) (i+3) = el T (i+3) + u^3*el T i := by
  have th : (3:K)=0 := by decide
  simp only [el]
  linear_combination (u * el T (i+2) + u^2*el T (i+1)) * th

lemma repeat3 (u : K) (m i : ℕ) :
    el (List.replicate (3*m) u) (3*i) = el (List.replicate m (u^3)) i := by
  induction m generalizing i with
  | zero =>
    cases i with
    | zero => simp
    | succ i => rw [Nat.mul_succ];simp [el]
  | succ m ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.mul_succ,Nat.mul_succ,List.replicate_succ,List.replicate_succ,
        List.replicate_succ,triple,← Nat.mul_succ,ih,ih,List.replicate_succ,el]

lemma repeatOne (u : K) (n : ℕ) : el (List.replicate n u) 1 = (n:K)*u := by
  induction n with
  | zero => simp [el]
  | succ m ih =>
    rw [List.replicate_succ,el,el0,ih,Nat.cast_succ];ring

lemma oddCoeff (u : K) (ne : u ≠ 0) (odd : m%2=1) (np : ∀ n : ℕ, m ≠ 3^n) :
    ∃ i : ℕ, i%2=1 ∧ 3*i ≤ m ∧ el (List.replicate m u) i ≠ 0 := by
  induction m using Nat.strong_induction_on generalizing u with
  | ind m ih =>
    have gt : 3 ≤ m := by have z := np 0;rw [pow_zero] at z;omega
    by_cases e : m%3=0
    · have mul : m = 3*(m/3) := by omega
      have step (n : ℕ) : m/3 ≠ 3^n := by
        intro z; apply np (n+1)
        rw [pow_succ,← z];omega
      obtain ⟨i,o,b',f⟩ := ih (m/3) (by omega) (u^3) (pow_ne_zero _ ne) (by omega) step
      refine ⟨3*i,by omega,by omega,?_⟩
      rw [mul,repeat3];exact f
    · refine ⟨1,by decide,gt,?_⟩
      rw [repeatOne]
      refine mul_ne_zero ?_ ne
      intro h'
      have hm := (ZMod.natCast_eq_zero_iff m 3).mp h'
      exact e (Nat.mod_eq_zero_of_dvd hm)

lemma constList {α : Type} (e : α → K) (S : List α) (v : K)
    (f : ∀ x ∈ S, e x=v) : S.map e = List.replicate S.length v := by
  induction S with
  | nil => rfl
  | cons x S ih =>
    rw [List.length_cons,List.replicate_succ,List.map_cons,f x (by simp),
      ih (fun y hy => f y (List.mem_cons_of_mem _ hy))]

theorem lastBlock (s : Signs A d S) (zeroes : OddRows A d w S b)
    (bd : w.totalDegree+b ≤ d) (bl : Block A d w S 1) (bt : 3 ≤ b)
    (odd : S.length%2=1) (cost : S.length ≤ 3*b) (np : ∀ n : ℕ, S.length ≠ 3^n) :
    Dv A d w := by
  classical
  by_contra nq
  obtain ⟨L,e,kL,ne,u⟩ := condition s bl (b:=b) (by omega) bd nq
  cases S with
  | nil => simp at odd
  | cons x T =>
    have val : ∀ z ∈ x::T, e z = e x := by
      intro z mem
      rcases List.mem_cons.mp mem with rfl|mz
      · rfl
      have seq : (x::T).Perm (z::x::T.erase z) :=
        ((List.perm_cons_erase mz).cons x).trans (List.Perm.swap ..)
      have h := kL _ (bl _ (.step seq (.nil _)))
      rw [mul_one] at h
      have lt := (Expr.var (e:=e) (show z ∈ x::T by simp [mz])).sub
        (.var (show x ∈ x::T by simp))
      rw [lt.test u (by omega)] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ne)
    have ex : e x ≠ 0 := by
      intro hx;have := u.1 x (by simp);simp [hx] at this
    obtain ⟨i,o,l,neq⟩ := oddCoeff _ ex odd np
    have p' := kL _ (zeroes i o (by omega))
    rw [(exprEl (List.Subset.refl _) i e).test u (by omega),constList e _ (e x) val] at p'
    exact neq ((mul_eq_zero.mp p').resolve_left ne)

end Sect212
end
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211
noncomputable section
namespace Sect212
set_option maxHeartbeats 1600000
variable {V : Type} {A : Set (P V)} {d b j k r t m : ℕ} {w x p : P V}
  {S : List (P V)} {a : ℕ → P V} {g g' : ℕ → Groups V}

/-- Arbitrary residual size m, with the only exceptions the powers of three. -/
theorem dropExceptPower (s : Signs A d S) (pa : Pair S j p)
    (len : S.length=2*j+m) (od : OddRows A d w S (j+b))
    (bd : w.totalDegree+(j+b) ≤ d) (bl : Block A d w S (j+1))
    (bt : 3 ≤ b) (odd : m%2=1) (cost : m ≤ 3*b) (np : ∀ n : ℕ, m ≠ 3^n) :
    Dv A d (w*p) := by
  induction pa generalizing w with
  | nil B =>
    simp only [mul_zero,zero_add] at len od bd
    rw [mul_one]
    exact lastBlock s od bd bl bt (by rw [len];exact odd) (by omega)
      (by rw [len];exact np)
  | @step B B' x y v j seq part ih =>
    have sg := s.restrict seq.symm.subset
    have sd := sg.restrict (show B' ⊆ x::y::B' from fun _ mr =>
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mr))
    have lo := lowSub (sg x (by simp)).1 (sg y (by simp)).1
    have l := seq.length_eq
    simp only [List.length_cons] at l
    have z := bmul (le_refl w.totalDegree) lo
    rw [← mul_assoc]
    refine ih sd (by omega) ?_ (by omega) ?_
    · refine peel s ?_ seq (by omega)
      rw [show j+b+1=j+1+b by omega];exact od
    · intro q pq;rw [mul_assoc];exact bl _ (.step seq pq)

lemma noMidPower {n : ℕ} (lt : 3^n < m) (gt : m < 3*3^n) :
    ∀ i : ℕ, m ≠ 3^i := by
  intro i z
  by_cases e : i ≤ n
  · have v := Nat.pow_le_pow_right (show 0 < 3 by decide) e
    omega
  · have v := Nat.pow_le_pow_right (show 0 < 3 by decide) (show n+1 ≤ i by omega)
    rw [pow_succ] at v;omega

def Gap (r j : ℕ) : Prop :=
  ∃ n : ℕ, 2*j+3^n=2*r+1 ∧ 3 ≤ 3^n ∧ 3^n ≤ 2*r+1-2*(r/2) ∧
    2*r+1-2*(r/2) < 3*3^n

theorem powerCriterion (st : Strip A (r+1) k r a g g') (ok : k%2=1)
    (hr : 2 ≤ r) (gj : Gap r j) :
    PC3Refutable A (r+1) ↔ ∀ i, Block A (r+1) 1 (cycle a g i) j := by
  obtain ⟨n,nj,ge,lo,hi⟩ := gj
  constructor
  · intro ref i p pa
    obtain ⟨_,fp⟩ := exprPair (List.Subset.refl _) pa (fun _ => 0)
    have l := fp.deg (st.signs i)
    rw [mul_comm];exact times (show Dv A (r+1) 1 from ref) p (by simp;omega)
  · intro allb
    have step (t : ℕ) (le : r/2 ≤ t) (lt : t < j)
        (upper : ∀ i, Block A (r+1) 1 (cycle a g i) (t+1)) :
        ∀ i, Block A (r+1) 1 (cycle a g i) t := by
      intro i p pa
      refine dropExceptPower (m:=2*r+1-2*t) (b:=r+1-t) (st.signs i) pa
        (by rw [cycle,List.length_cons,st.len];omega) ?_ (by simp;omega) (upper i)
        (by omega) (by omega) (by omega) (noMidPower (n:=n) (by omega) (by omega))
      rw [show t+(r+1-t)=r+1 by omega]
      exact st.rows ok i
    have loop (b t : ℕ) (eq : b+t=j) (le : r/2 ≤ t) :
        ∀ i, Block A (r+1) 1 (cycle a g i) t := by
      induction b generalizing t with
      | zero => rw [show t=j by omega];exact allb
      | succ b ih => exact step t le (by omega) (ih (t+1) (by omega) (by omega))
    have g0 := loop (j-r/2) (r/2) (by omega) le_rfl
    have u : r/2-1+1=r/2 := by omega
    apply st.short (j:=r/2-1) ok (by omega)
    rw [u];exact g0

lemma powRange (s : ℕ) (h : 3 ≤ s) :
    ∃ n : ℕ, 3 ≤ 3^n ∧ 3^n ≤ s ∧ s < 3*3^n := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases small : s<9
    · exact ⟨1,by decide,by simpa using h,by simpa using small⟩
    obtain ⟨n,u,v,z⟩ := ih (s/3) (by omega) (by omega)
    refine ⟨n+1,?_,?_,?_⟩ <;> rw [pow_succ] <;> omega

lemma gapExists (r : ℕ) (h : 2 ≤ r) : ∃ j, Gap r j := by
  obtain ⟨n,u,v,z⟩ := powRange (2*r+1-2*(r/2)) (by omega)
  have odd : 3^n%2=1 := by
    clear u v z
    induction n with
    | zero => rfl
    | succ i ih => rw [pow_succ];omega
  exact ⟨(2*r+1-3^n)/2,n,by omega,u,v,z⟩

theorem allTargets (k r : ℕ) (hk : 3 ≤ k) (ok : k%2=1) (hr : 2 ≤ r) :
    let V := Fin (r*k+1)
    let A := color3System (genMycielski k r)
    ∃ (j : ℕ) (a : ℕ → P V) (g g' : ℕ → Groups V),
      Gap r j ∧ Strip A (r+1) k r a g g' ∧
      ((¬ PC3Refutable A (r+1)) ↔ ∃ (i : ℕ) (p : P V) (L : Test V),
        Pair (cycle a g i) j p ∧ Kills A (r+1) L ∧ L p = 1) := by
  dsimp only
  cases r with
  | zero => omega
  | succ n =>
    obtain ⟨j,hj⟩ := gapExists (n+1) hr
    obtain ⟨_,u,v⟩ := build k n (n+1+1) hk (by omega)
    have st := walkStrip u v
    refine ⟨_,_,_,_,hj,st,?_⟩
    rw [powerCriterion st ok hr hj]
    constructor
    · intro nr
      by_contra h'
      apply nr
      intro i p pa
      rw [one_mul]
      by_contra no
      let E := space (color3System (genMycielski k (n+1))) (n+1+1)
      obtain ⟨L,q,gp⟩ := LinearMap.exists_extend_of_notMem (K:=K) (V:=P (Fin ((n+1)*k+1)))
        (p:=E) (v:=p) (V':=K) (0 : E →ₗ[K] K) (show p ∉ E from no) 1
      exact h' ⟨i,p,L,pa,fun _ hp => DFunLike.congr_fun q ⟨_,hp⟩,gp⟩
    · rintro ⟨i,p,L,pa,kill,val⟩ ref
      have z := kill _ (ref i p pa)
      rw [one_mul,val] at z
      exact one_ne_zero z

end Sect212
end
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211 Finset
noncomputable section
namespace Sect212
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {I : Type} [DecidableEq I] {U A B R : Finset I} {x : I} {d k n s t : ℕ} {f g : Finset I → K}

abbrev Tab (I : Type) := Finset I → K

def level (U : Finset I) (s : ℕ) (f : Tab I) := ∑ A ∈ powersetCard s U, f A

def shift (f : Tab I) (x : I) : Tab I := fun A => f (insert x A)
def avoid (f : Tab I) (x : I) : Tab I := fun A => f A - f (insert x A)

def Mass (U : Finset I) (k d : ℕ) (f : Tab I) : Prop :=
  ∀ A ⊆ U, ∀ t : ℕ, A.card+t ≤ d →
    level (U \ A) t (fun T => f (A ∪ T)) = ((k-A.card).choose t : K)*f A

lemma levelIns (hx : x ∉ U) (f : Tab I) (s : ℕ) :
    level (insert x U) (s+1) f = level U (s+1) f + level U s (shift f x) := by
  unfold level
  rw [powersetCard_succ_insert hx,sum_union,sum_image]
  · rfl
  · intro A hA B hB eq
    have a : x ∉ A := fun m => hx ((mem_powersetCard.mp hA).1 m)
    have b : x ∉ B := fun m => hx ((mem_powersetCard.mp hB).1 m)
    simpa only [erase_insert a,erase_insert b] using congrArg (fun C : Finset I => C.erase x) eq
  · rw [Finset.disjoint_left]
    intro A hA hB
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hB
    exact hx ((mem_powersetCard.mp hA).1 (mem_insert_self _ _))

@[simp] lemma level0 (U : Finset I) (f : Tab I) : level U 0 f = f ∅ := by
  simp [level]
lemma levelSub (U : Finset I) (s : ℕ) (f g : Tab I) :
    level U s (fun A => f A-g A) = level U s f - level U s g :=
  sum_sub_distrib ..
lemma levelScale (U : Finset I) (s : ℕ) (c : K) (f : Tab I) :
    level U s (fun A => c*f A) = c*level U s f :=
  (mul_sum ..).symm
lemma levelCong (eq : ∀ A ⊆ U, A.card=s → f A = g A) :
    level U s f = level U s g :=
  sum_congr rfl fun _ h => eq _ (mem_powersetCard.mp h).1 (mem_powersetCard.mp h).2

lemma cardMore (h : B ⊆ U \ A) (v : B.card=t) : (A ∪ B).card=A.card+t := by
  rw [card_union_of_disjoint _ ,v]
  rw [Finset.disjoint_left]
  intro i hA hB;exact (mem_sdiff.mp (h hB)).2 hA

lemma more (h : A ⊆ U) (g' : B ⊆ U \ A) : A ∪ B ⊆ U :=
  union_subset h (fun _ m => (mem_sdiff.mp (g' m)).1)

lemma mass0 (U : Finset I) (k : ℕ) (f : Tab I) : Mass U k 0 f := by
  intro A _ t z
  have tt : t=0 := by omega
  subst t;simp

lemma miss (hx : x ∉ U) (a : A ⊆ U) : x ∉ A := fun h => hx (a h)

lemma splitLevel (hx : x ∉ U) (a : A ⊆ U) (f : Tab I) (s : ℕ) :
    level (insert x U \ A) (s+1) (fun T => f (A ∪ T)) =
      level (U \ A) (s+1) (fun T => f (A ∪ T)) +
      level (U \ A) s (fun T => shift f x (A ∪ T)) := by
  have e : insert x U \ A = insert x (U \ A) := by
    ext t; by_cases z : t=x
    · subst t; simp [miss hx a]
    · simp [z]
  rw [e,levelIns (show x ∉ U \ A from fun h => hx (mem_sdiff.mp h).1)]
  unfold shift; simp only [union_insert]

lemma massOne (hx : x ∉ U) (p : Mass (insert x U) (k+1) (d+1) f) :
    Mass U k d (shift f x) := by
  intro A ha i hi
  have e := p (insert x A) (insert_subset_insert x ha) i
    (by rw [card_insert_of_notMem (miss hx ha)];omega)
  have sub : insert x U \ insert x A = U \ A := by
    ext y;by_cases h : y=x
    · subst y;simp [hx]
    · simp [h]
  rw [sub, card_insert_of_notMem (miss hx ha),Nat.add_sub_add_right] at e
  simpa only [shift,insert_union] using e

lemma massZero (hx : x ∉ U) (p : Mass (insert x U) (k+1) d f)
    (q : Mass U k d g) (agree : ∀ A ⊆ U, A.card<d → g A=shift f x A)
    (bd : d ≤ k+1) : Mass U (k+1) d (f-g) := by
  intro A ha i hi
  cases i with
  | zero => simp
  | succ i =>
    have r := p A (Subset.trans ha (subset_insert x U)) (i+1) hi
    rw [splitLevel hx ha] at r
    have ag : level (U \ A) i (fun T => shift f x (A ∪ T)) =
        level (U \ A) i (fun T => g (A ∪ T)) := by
      apply levelCong; intro B hB hb
      exact (agree _ (more ha hB) (by rw [cardMore hB hb];omega)).symm
    rw [ag,q A ha i (by omega)] at r
    simp only [Pi.sub_apply,levelSub]
    rw [q A ha (i+1) hi,eq_sub_iff_add_eq.mpr r,
      show k+1-A.card=k-A.card+1 by omega,Nat.choose_succ_succ,Nat.cast_add]
    ring

end Sect212
end
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211 Finset
noncomputable section
namespace Sect212
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {I : Type} [DecidableEq I] {U A B R : Finset I} {x : I} {d k n s t : ℕ} {f g : Finset I → K}

def revMass (f : Tab I) (A : Finset I) : K :=
    ∑ B ∈ A.powerset, (-1:K)^B.card * f B

lemma revInsert (f : Tab I) (h : x ∉ A) :
    revMass f (insert x A) = revMass (avoid f x) A := by
  unfold revMass
  rw [powerset_insert,sum_union,sum_image]
  · rw [← sum_add_distrib]
    apply sum_congr rfl;intro B hB
    rw [card_insert_of_notMem (miss h (mem_powerset.mp hB)),pow_succ]
    unfold avoid;ring
  · intro B hB C hC eq
    have b := miss h (mem_powerset.mp hB)
    have c := miss h (mem_powerset.mp hC)
    simpa only [erase_insert b,erase_insert c] using congrArg (fun D : Finset I => D.erase x) eq
  · rw [Finset.disjoint_left]
    intro B hB hC
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hC
    exact h ((mem_powerset.mp hB) (mem_insert_self _ _))

lemma revSub (f g : Tab I) (A : Finset I) :
    revMass (f-g) A = revMass f A - revMass g A := by
  simp only [revMass,Pi.sub_apply,mul_sub,sum_sub_distrib]

lemma Mass.less (p : Mass U k d f) (v : s ≤ d) : Mass U k s f :=
  fun A e i hi => p A e i (by omega)

lemma Mass.sub (p : Mass U k d f) (q : Mass U k d g) : Mass U k d (f-g) := by
  intro A e i hi
  simp only [Pi.sub_apply,levelSub,p A e i hi,q A e i hi,mul_sub]

lemma zeroChoice (k d : ℕ) (a : K) (pos : 0 < d)
    (h : ∀ i ≤ d, (((k+d).choose i:K))*a = (k.choose i:K)*a) : a=0 := by
  induction k with
  | zero =>
    have e := h d le_rfl
    simpa [Nat.choose_eq_zero_of_lt pos] using e
  | succ k ih =>
    apply ih
    intro i hi
    induction i with
    | zero => simp
    | succ i u =>
      have w := h (i+1) hi
      rw [show k+1+d=k+d+1 by omega,Nat.choose_succ_succ,Nat.choose_succ_succ,Nat.cast_add,
        Nat.cast_add,add_mul,add_mul,u (by omega)] at w
      exact add_left_cancel w

/-- On the boundary N=k+d, specifying the all-zero moments on d-sets
    determines all moments below degree d. No modular division is used. -/
lemma boundaryZero (p : Mass U k d f) (size : U.card=k+d) (bd : d ≤ k)
    (z : ∀ B ⊆ U, B.card=d → revMass f B=0) :
    ∀ A ⊆ U, A.card ≤ d → f A=0 := by
  induction d generalizing U f with
  | zero =>
    intro A _ le
    have t' : A=∅ := card_eq_zero.mp (by omega)
    subst A;simpa [revMass] using z ∅ (empty_subset _) rfl
  | succ d ih =>
    have one (x : I) (hx : x ∈ U) (A : Finset I) (a : A ⊆ U.erase x) (le : A.card ≤ d) :
        f A=f (insert x A) := by
      have hu : x ∉ U.erase x := notMem_erase x U
      have r : Mass (insert x (U.erase x)) (k-1+1) (d+1) f := by
        rw [insert_erase hx,show k-1+1=k by omega];exact p
      have q := massZero hu (r.less (show d≤d+1 by omega)) (massOne hu r)
        (fun _ _ _ => rfl) (by omega)
      rw [show k-1+1=k by omega] at q
      have z' (B : Finset I) (b : B ⊆ U.erase x) (e : B.card=d) :
          revMass (avoid f x) B=0 := by
        rw [← revInsert f (miss hu b)]
        exact z _ (insert_subset hx (Subset.trans b (erase_subset ..)))
          (by rw [card_insert_of_notMem (miss hu b),e])
      have t' := ih (f:=avoid f x) q
        (by rw [card_erase_of_mem hx];omega) (by omega) z' A a le
      exact sub_eq_zero.mp t'
    have all (A : Finset I) (hA : A ⊆ U) (e : A.card≤d+1) : f A=f ∅ := by
      induction A using Finset.induction_on with
      | empty => rfl
      | @insert x A hx ih' =>
        obtain ⟨hxU,s⟩ := insert_subset_iff.mp hA
        rw [card_insert_of_notMem hx] at e
        have v : A ⊆ U.erase x := fun i hi =>
          mem_erase.mpr ⟨fun eq => hx (eq ▸ hi),s hi⟩
        exact (one x hxU A v (by omega)).symm.trans (ih' s (by omega))
    have empty : f ∅=0 := by
      apply zeroChoice k (d+1) _ (by omega)
      intro i hi
      have q := p ∅ (empty_subset _) i (by simpa using hi)
      simp only [sdiff_empty,empty_union,card_empty,Nat.sub_zero] at q
      have h : level U i f=level U i (fun _ => f ∅) :=
        levelCong (fun B hB e => all B hB (by omega))
      rw [h] at q
      simpa only [level,sum_const,card_powersetCard,size,nsmul_eq_mul] using q
    exact fun A s e => (all A s e).trans empty

end Sect212
end
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211 Finset
noncomputable section
namespace Sect212
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {I : Type} [DecidableEq I] {U A B R : Finset I} {x : I} {d k n s t : ℕ} {f g : Finset I → K}

def atom (B : Finset I) : Tab I := fun A => if A ⊆ B then 1 else 0

lemma atomMass (e : B ⊆ U) (sz : B.card=k) (d : ℕ) : Mass U k d (atom B) := by
  intro A _ i _
  by_cases a : A ⊆ B
  · have sq : powersetCard i (B \ A) ⊆ powersetCard i (U \ A) := by
      intro T hT
      obtain ⟨s,v⟩ := mem_powersetCard.mp hT
      exact mem_powersetCard.mpr ⟨fun y m => by
        obtain ⟨b,c⟩ := mem_sdiff.mp (s m)
        exact mem_sdiff.mpr ⟨e b,c⟩,v⟩
    have v : level (U \ A) i (fun T => atom B (A ∪ T)) =
        level (B \ A) i (fun _ => (1:K)) := by
      unfold level; symm
      refine Eq.trans (b:=∑ T ∈ powersetCard i (B \ A), atom B (A ∪ T)) ?_ ?_
      · apply sum_congr rfl;intro T hT
        have a' := more a (mem_powersetCard.mp hT).1
        simp [atom,a']
      · refine sum_subset sq ?_
        intro T hT m
        obtain ⟨s,c⟩ := mem_powersetCard.mp hT
        have z : ¬ A ∪ T ⊆ B := by
          intro t'
          apply m;apply mem_powersetCard.mpr
          exact ⟨fun y my => mem_sdiff.mpr ⟨t' (mem_union_right _ my),
            (mem_sdiff.mp (s my)).2⟩,c⟩
        simp [atom,z]
    rw [v]
    simp [level,card_powersetCard,card_sdiff_of_subset a,sz,atom,a]
  · have z (T : Finset I) : ¬ A ∪ T ⊆ B :=
      fun t' => a (Subset.trans subset_union_left t')
    simp [level,atom,z,a]

lemma atomRev (A B : Finset I) :
    revMass (atom B) A = if Disjoint A B then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp [revMass,atom]
  | @insert x A hx ih =>
    rw [revInsert _ hx]
    by_cases e : x ∈ B
    · have z : avoid (atom B) x = 0 := by
        funext T;simp [avoid,atom,insert_subset_iff,e]
      simp [z,revMass,disjoint_insert_left,e]
    · have z : avoid (atom B) x = atom B := by
        funext T;simp [avoid,atom,insert_subset_iff,e]
      rw [z,ih];simp [disjoint_insert_left,e]

def model (U : Finset I) (k : ℕ) (f : Tab I) : Tab I :=
  fun A => ∑ J ∈ powersetCard k U, revMass f (U \ J) * atom J A

lemma modelMass (U : Finset I) (k d : ℕ) (f : Tab I) : Mass U k d (model U k f) := by
  intro A ha i hi
  simp only [model,level]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro J hj
  obtain ⟨h,v⟩ := mem_powersetCard.mp hj
  rw [← mul_sum]
  have z := atomMass h v d A ha i hi
  unfold level at z
  rw [z];ring

lemma modelRev (h : U.card=k+d) (a : A ⊆ U) (c : A.card=d) (f : Tab I) :
    revMass (model U k f) A = revMass f A := by
  have g : revMass (model U k f) A =
      ∑ J ∈ powersetCard k U, revMass f (U \ J) * revMass (atom J) A := by
    simp only [revMass,model,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro J _
    apply sum_congr rfl
    intro T _
    ring
  rw [g,sum_eq_single (U \ A)]
  · have u : U \ (U \ A) = A := by
      ext y; simp only [mem_sdiff]
      constructor
      · intro z;exact by_contra fun ny => z.2 ⟨z.1,ny⟩
      · intro z;exact ⟨a z,fun t' => t'.2 z⟩
    have dis : Disjoint A (U \ A) := Finset.disjoint_left.mpr
      fun _ m v => (mem_sdiff.mp v).2 m
    rw [u,atomRev,ite_eq_left dis,mul_one]
  · intro J hJ ne
    obtain ⟨j,l⟩ := mem_powersetCard.mp hJ
    have z : ¬Disjoint A J := by
      intro dj
      have sub : J ⊆ U \ A := fun x m =>
        mem_sdiff.mpr ⟨j m,fun v => Finset.disjoint_left.mp dj v m⟩
      exact ne (eq_of_subset_of_card_le sub (by rw [card_sdiff_of_subset a];omega))
    rw [atomRev,ite_eq_right z,mul_zero]
  · intro bad
    exact (bad (mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset a];omega⟩)).elim

lemma boundaryRepr (p : Mass U k d f) (size : U.card=k+d) (bd : d ≤ k) :
    ∀ A ⊆ U, A.card ≤ d → f A=model U k f A := by
  have z := boundaryZero (p.sub (modelMass U k d f)) size bd (by
    intro A a v
    rw [revSub,modelRev size a v,sub_self])
  intro A a v
  exact sub_eq_zero.mp (z A a v)

end Sect212
end
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211 Finset
noncomputable section
namespace Sect212
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {I : Type} [DecidableEq I] {U A B R : Finset I} {x : I} {d k n s t : ℕ} {f g : Finset I → K}

def inflate (k s : ℕ) (f : Tab I) : Tab I :=
  fun A => ((k-A.card).choose (s-A.card) : K) * f A

lemma inflateMass (p : Mass U k d f) (h : d ≤ s) :
    Mass U s d (inflate k s f) := by
  intro A a i hi
  have q : level (U \ A) i (fun T => inflate k s f (A ∪ T)) =
      level (U \ A) i (fun T => ((k-(A.card+i)).choose (s-(A.card+i)):K) * f (A ∪ T)) := by
    apply levelCong
    intro T s' c
    unfold inflate;rw [cardMore s' c]
  rw [q,levelScale,p A a i hi]
  have t' := Nat.choose_mul (n:=k-A.card) (k:=s-A.card) (s:=i) (by omega)
  unfold inflate
  rw [← Nat.sub_sub,← Nat.sub_sub,← mul_assoc,mul_comm (_:K) (↑((k-A.card).choose i)),
      ← Nat.cast_mul,← t',Nat.cast_mul]
  ring

def paste (d : ℕ) (f g : Tab I) : Tab I :=
  fun A => if A.card ≤ d then f A else g A

lemma massPaste (p : Mass U k d f) (q : Mass U (d+1) (d+1) g)
    (ag : ∀ A ⊆ U, A.card ≤ d → inflate k (d+1) f A=g A) :
    Mass U k (d+1) (paste d f g) := by
  intro A a i hi
  by_cases e : A.card+i ≤ d
  · have v : level (U \ A) i (fun T => paste d f g (A ∪ T)) =
        level (U \ A) i (fun T => f (A ∪ T)) := by
      apply levelCong;intro T sub eq
      exact ite_eq_left (by rw [cardMore sub eq];omega)
    rw [v,p A a i e,paste,ite_eq_left (by omega)]
  cases i with
  | zero => simp
  | succ j =>
    have v : level (U \ A) (j+1) (fun T => paste d f g (A ∪ T)) =
        level (U \ A) (j+1) (fun T => g (A ∪ T)) := by
      apply levelCong;intro T sub eq
      exact ite_eq_right (by rw [cardMore sub eq];omega)
    rw [v,q A a _ hi,← ag A a (by omega),inflate,paste,ite_eq_left (by omega),
        show d+1-A.card=j+1 by omega,Nat.choose_self,Nat.cast_one,one_mul]

def combine (x : I) (g h : Tab I) : Tab I :=
  fun A => if x ∈ A then g (A.erase x) else h A + g A

lemma massCombine (hx : x ∉ U) (p : Mass U k d f) (q : Mass U (k+1) d g)
    (bd : d ≤ k+1) : Mass (insert x U) (k+1) d (combine x f g) := by
  intro A a i hi
  by_cases mem : x ∈ A
  · let B := A.erase x
    have sub : B ⊆ U := by
      intro y m
      exact (mem_insert.mp (a (mem_erase.mp m).2)).resolve_left (mem_erase.mp m).1
    have h : A=insert x B := (insert_erase mem).symm
    rw [h,card_insert_of_notMem (miss hx sub)] at hi ⊢
    have eq : insert x U \ insert x B = U \ B := by
      ext y;by_cases e : y=x
      · subst y;simp [hx]
      · simp [e]
    rw [eq,Nat.add_sub_add_right]
    have v : level (U \ B) i (fun T => combine x f g (insert x B ∪ T)) =
        level (U \ B) i (fun T => f (B ∪ T)) := by
      apply levelCong;intro T e _
      rw [insert_union,combine,ite_eq_left (mem_insert_self ..),
        erase_insert (miss hx (more sub e))]
    rw [v,p B sub i (by omega),combine,ite_eq_left (mem_insert_self ..),erase_insert (miss hx sub)]
  · have sub : A ⊆ U := fun y m => (mem_insert.mp (a m)).resolve_left (fun e => mem (e ▸ m))
    cases i with
    | zero => simp
    | succ i =>
      have v : level (U \ A) (i+1) (fun T => combine x f g (A ∪ T)) =
          level (U \ A) (i+1) (fun T => g (A ∪ T)+f (A ∪ T)) := by
        apply levelCong;intro T e _;exact ite_eq_right (miss hx (more sub e))
      have z : level (U \ A) i (fun T => shift (combine x f g) x (A ∪ T)) =
          level (U \ A) i (fun T => f (A ∪ T)) := by
        apply levelCong;intro T e _
        rw [shift,combine,ite_eq_left (mem_insert_self ..),erase_insert (miss hx (more sub e))]
      have add (U : Finset I) (s : ℕ) (f g : Tab I) :
          level U s (fun T => f T+g T) = level U s f+level U s g := sum_add_distrib
      rw [splitLevel hx sub,v,z,add,q A sub (i+1) hi,p A sub (i+1) hi,p A sub i (by omega),
        combine,ite_eq_right mem,show k+1-A.card=k-A.card+1 by omega,Nat.choose_succ_succ,
        Nat.cast_add]
      ring

/-- Adjacent-order extension of slice moments through the middle dimension. -/
theorem extendMass (p : Mass U k d f) (size : 2*d+1 ≤ U.card) (bk : U.card ≤ k) :
    ∃ g : Tab I, Mass U k (d+1) g ∧ ∀ A ⊆ U, A.card ≤ d → g A=f A := by
  induction U using Finset.induction_on generalizing k d f with
  | empty => simp at size
  | @insert x U hx ih =>
    rw [card_insert_of_notMem hx] at size bk
    by_cases b : U.card=2*d
    · have m := inflateMass p (show d≤d+1 by omega)
      have z := boundaryRepr m (by rw [card_insert_of_notMem hx];omega) (by omega)
      refine ⟨_,massPaste p (modelMass _ _ _ _) z,?_⟩
      intro A _ a; exact ite_eq_left a
    have k' : k-1+1=k := by omega
    rw [← k'] at p
    have old : ∃ g : Tab I, Mass U (k-1) d g ∧
        ∀ A ⊆ U, A.card < d → g A = shift f x A := by
      cases d with
      | zero => exact ⟨_,mass0 _ _ (shift f x),fun _ _ _ => rfl⟩
      | succ i =>
        obtain ⟨g,a,c⟩ := ih (massOne hx p) (by omega) (by omega)
        exact ⟨g,a,fun A m t => c A m (by omega)⟩
    obtain ⟨g,q,ag⟩ := old
    have z := massZero hx p q ag (by omega)
    obtain ⟨f₁,p₁,t₁⟩ := ih q (by omega) (by omega)
    obtain ⟨f₀,p₀,t₀⟩ := ih z (by omega) (by omega)
    refine ⟨combine x f₁ f₀,?_,?_⟩
    · rw [← k'];exact massCombine hx p₁ p₀ (by omega)
    intro A a le
    by_cases mem : x ∈ A
    · have sub : A.erase x ⊆ U := by
        intro y h
        exact (mem_insert.mp (a (mem_erase.mp h).2)).resolve_left (mem_erase.mp h).1
      have t : (A.erase x).card < d := by
        have := card_pos.mpr (show A.Nonempty from ⟨x,mem⟩)
        rw [card_erase_of_mem mem];omega
      rw [combine,ite_eq_left mem,t₁ _ sub (by omega),ag _ sub t,shift,insert_erase mem]
    · have sub : A ⊆ U := fun y m => (mem_insert.mp (a m)).resolve_left (fun e => mem (e ▸ m))
      rw [combine,ite_eq_right mem,t₀ A sub le,t₁ A sub le,Pi.sub_apply,sub_add_cancel]

end Sect212
end
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211 Finset
noncomputable section
namespace Sect212
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {I : Type} [DecidableEq I] {U A B R : Finset I} {x : I} {d k n s t : ℕ} {f g : Finset I → K}

lemma massShift (p : Mass U k (d+1) f) (mem : x ∈ U) (bk : U.card ≤ k) :
    Mass U k d (shift f x) := by
  let W := U.erase x
  have hx : x ∉ W := notMem_erase _ _
  have e : U = insert x W := (insert_erase mem).symm
  rw [e,card_insert_of_notMem hx] at bk
  have e' : k=k-1+1 := by omega
  rw [e,e'] at p
  have v := massOne hx p
  intro A ha i hi
  by_cases h : x ∈ A
  · have z : ∀ T : Finset I, shift f x (A ∪ T) = f (A ∪ T) :=
      fun T => by rw [shift,insert_eq_of_mem (mem_union_left _ h)]
    simp only [z]
    rw [shift,insert_eq_of_mem h,e,e'] 
    exact p _ (by rw [← e];exact ha) i (by omega)
  have a : A ⊆ W := fun y m => mem_erase.mpr ⟨fun u => h (u ▸ m),ha m⟩
  cases i with
  | zero => simp
  | succ i =>
    have eq : shift (shift f x) x = shift f x := by funext T;simp [shift]
    rw [e,splitLevel hx a,eq,v A a _ hi, v A a _ (by omega),
      show k-A.card=k-1-A.card+1 by have := card_le_card a;omega,
      Nat.choose_succ_succ,Nat.cast_add]
    ring

def moment (f : Tab I) : Test I :=
  Finsupp.lsum K (fun s : I →₀ ℕ => (LinearMap.id : K →ₗ[K] K).smulRight (f s.support)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

lemma momMo (f : Tab I) (m : I →₀ ℕ) (c : K) :
    moment f (monomial m c) = c*f m.support := by
  unfold moment
  exact (Finsupp.lsum_single K
    (fun s : I →₀ ℕ => (LinearMap.id : K →ₗ[K] K).smulRight (f s.support)) m c)

end Sect212
end
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211 Finset
noncomputable section
namespace Sect212
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {I : Type} [DecidableEq I] {U A B R : Finset I} {x : I} {d k n s t : ℕ} {f g : Finset I → K}

@[simp] lemma momOne (f : Tab I) : moment f 1 = f ∅ := by
  rw [MvPolynomial.one_def,momMo];simp

lemma momX (f : Tab I) (x : I) (p : P I) :
    moment f (X x*p)=moment (shift f x) p := by
  induction p using MvPolynomial.induction_on' with
  | add a b ih jh => rw [mul_add,map_add,ih,jh,map_add]
  | monomial m a =>
    have e : (X x : P I)=monomial (Finsupp.single x 1) 1 := rfl
    rw [e,monomial_mul_monomial,momMo,momMo,one_mul,Finsupp.support_add_eq_union,
       Finsupp.support_single _ (by decide),singleton_union,shift]

lemma momAgree [Fintype I] (ag : ∀ A ⊆ (univ : Finset I), A.card ≤ d → f A = g A)
    (p : P I) (bd : p.totalDegree ≤ d) : moment f p=moment g p := by
  apply support_sum (fun t => moment f t=moment g t) (by simp)
    (by intro a b c e; rw [map_add,c,e,map_add]) p
  rintro _ h ⟨m,c,rfl⟩
  by_cases z : c=0
  · simp [z]
  rw [momMo,momMo,ag _ (subset_univ _) ?_]
  have v := Multiset.toFinset_card_le (m:=m.toMultiset)
  rw [Finsupp.toFinset_toMultiset] at v
  refine v.trans (le_trans ?_ (h.trans bd))
  rw [totalDegree_monomial _ z]
  exact le_of_eq (Finsupp.card_toMultiset _)

lemma momEl (f : Tab I) (l : List I) (hl : l.Nodup) (s : ℕ) :
    moment f (el (l.map X) s)=level l.toFinset s f := by
  induction l generalizing s f with
  | nil =>
    cases s with
    | zero => simp
    | succ i => simp only [List.map_nil,el,map_zero,List.toFinset_nil,level]
                symm
                apply sum_eq_zero
                intro A a
                have := card_le_card (mem_powersetCard.mp a).1
                have := (mem_powersetCard.mp a).2
                simp_all
  | cons x l ih =>
    have ⟨hx,h⟩ := List.nodup_cons.mp hl
    cases s with
    | zero => simp
    | succ i =>
      rw [List.map_cons,el,map_add,momX,ih _ h,ih _ h,List.toFinset_cons,
          levelIns (show x ∉ l.toFinset by simpa using hx)]

lemma massLift (p : Mass U k s f) (le : s ≤ d) (bd : 2*d ≤ U.card+1) (bk : U.card ≤ k) :
    ∃ g : Tab I, Mass U k d g ∧ ∀ A ⊆ U, A.card ≤ s → g A=f A := by
  induction d with
  | zero => exact ⟨_,mass0 _ _ f,fun _ _ _ => rfl⟩
  | succ i ih =>
    by_cases e : s=i+1
    · exact ⟨_,e ▸ p,fun _ _ _ => rfl⟩
    obtain ⟨h,v,hv⟩ := ih (by omega) (by omega)
    obtain ⟨g,u,gu⟩ := extendMass v (by omega) bk
    exact ⟨g,u,fun A a c => (gu A a (by omega)).trans (hv A a c)⟩

end Sect212
end
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211 Finset
noncomputable section
namespace Sect212
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {I : Type} [DecidableEq I] {U A B R : Finset I} {x : I} {d k n s t : ℕ} {f g : Finset I → K}

def trE (l : List (P I)) (i : ℕ) : P I :=
  ∑ j ∈ range (i+1), ((l.length-j).choose (i-j) : P I)*el l j

lemma trPascal (l : List (P I)) (i : ℕ) :
    (∑ j ∈ range (i+1+1), ((l.length+1-j).choose (i+1-j) : P I)*el l j) =
      trE l (i+1) + trE l i := by
  unfold trE
  rw [sum_range_succ _ (i+1),sum_range_succ _ (i+1)]
  simp only [Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,one_mul]
  rw [add_right_comm _ (el l (i+1)),← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j hj
  have le := mem_range.mp hj
  by_cases gt : l.length < j
  · rw [elOut _ _ gt];simp
  rw [show i+1-j=i-j+1 by omega,show l.length+1-j=l.length-j+1 by omega,
     Nat.choose_succ_succ,Nat.cast_add,add_mul,add_comm]

lemma trRec (l : List (P I)) (z : P I) (i : ℕ) :
    trE (z::l) (i+1) = trE l (i+1)+(z+1)*trE l i := by
  have h := trPascal l i
  unfold trE at *
  rw [List.length_cons,sum_range_succ'] 
  rw [sum_range_succ'] at h
  simp only [Nat.add_sub_add_right,el,el0, mul_add,sum_add_distrib] at h ⊢
  rw [add_mul (z:P I) 1, one_mul,mul_sum]
  have w : (∑ j ∈ range (i+1), ((l.length-j).choose (i-j) : P I)*(z*el l j)) =
      (∑ j ∈ range (i+1), z*(((l.length-j).choose (i-j) : P I)*el l j)) :=
    sum_congr rfl (fun _ _ => mul_left_comm ..)
  rw [w]
  linear_combination h

lemma affineEl (l : List (P I)) (i : ℕ) :
    el (l.map (·+1)) i=trE l i := by
  induction l generalizing i with
  | nil =>
    cases i with
    | zero => simp [trE]
    | succ i =>
      unfold trE
      rw [sum_range_succ'];simp [el]
  | cons z l ih =>
    cases i with
    | zero => simp [trE]
    | succ i => rw [List.map_cons,el,ih,ih,trRec]

end Sect212
end
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211 Finset
noncomputable section
namespace Sect212
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {I : Type} [DecidableEq I] {U A B R : Finset I} {x : I} {d k n s t : ℕ} {f g : Finset I → K}

lemma repOneEl {C : Type} [CommRing C] (n i : ℕ) :
    el (List.replicate n (1:C)) i = ((n.choose i):C) := by
  induction n generalizing i with
  | zero => cases i <;> simp [el]
  | succ n ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.replicate_succ,el,ih,ih,Nat.choose_succ_succ,Nat.cast_add];ring

lemma offThree (n i : ℕ) (h : i%3 ≠ 0) :
    el (List.replicate (3*n) (1:K)) i = 0 := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => omega
    | succ i => simp [el]
  | succ n ih =>
    rw [Nat.mul_succ,List.replicate_succ,List.replicate_succ,List.replicate_succ]
    have z : (3:K)=0 := by decide
    match i with
    | 0 => omega
    | 1 =>
      simp only [el,el0]
      linear_combination ih 1 (by decide) + z
    | 2 =>
      simp only [el,el0]
      linear_combination ih 2 (by decide) + (el (List.replicate (3*n) (1:K)) 1 + 1) * z
    | i+3 =>
      rw [triple,ih _ h,ih i (by omega),mul_zero,add_zero]

lemma choosePow (n i : ℕ) (h : i < 3^n) (hi : 0 < i) :
    ((3^n).choose i : K) = 0 := by
  induction n generalizing i with
  | zero => rw [pow_zero] at h;omega
  | succ n ih =>
    rw [← repOneEl,pow_succ']
    by_cases m : i%3=0
    · rw [pow_succ] at h
      rw [show i=3*(i/3) by omega,repeat3,one_pow,repOneEl]
      exact ih _ (by omega) (by omega)
    exact offThree _ _ m

lemma chooseShift (n a i : ℕ) (h : i < 3^n) :
    ((a+3^n).choose i : K) = (a.choose i : K) := by
  induction a generalizing i with
  | zero =>
    cases i with
    | zero => simp
    | succ i => simp [choosePow _ _ h (Nat.succ_pos i)]
  | succ a ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.succ_add,Nat.choose_succ_succ,Nat.choose_succ_succ,Nat.cast_add,
        Nat.cast_add,ih _ h,ih _ (by omega)]

end Sect212
end
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211 Finset
noncomputable section
namespace Sect212
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {I : Type} [DecidableEq I] {U A B R : Finset I} {x : I} {d k n s t : ℕ} {f g : Finset I → K}

lemma elPad (l : List (P I)) (k i : ℕ) :
    el (List.replicate k 0 ++ l) i=el l i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append]
    cases i with
    | zero => simp
    | succ i => rw [el,ih,zero_mul,add_zero]

lemma elBalance (k i : ℕ) (h : i%2=1) :
    el ((List.replicate k (0:P I) ++ List.replicate k 1).map (·+1)) i = 0 := by
  have two : (1:P I)+1 = -1 := by
    apply eq_neg_of_add_eq_zero_left
    convert (three (V:=I)) using 1;ring
  let a := List.replicate k (1:P I)
  let b := List.replicate k (-1:P I)
  rw [List.map_append,List.map_replicate,List.map_replicate,zero_add,two]
  have e : (a++b).map Neg.neg=b++a := by simp [a,b]
  have neg : (-1:P I)^i= -1 := by
    rw [show i=2*(i/2)+1 by omega,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul]
  have z := elNeg (a++b) i
  rw [e,elPerm List.perm_append_comm,neg,neg_one_mul] at z
  change el (a++b) i=0
  linear_combination -z + el (a++b) i * three

lemma mapMulNat (L : Test I) (p : P I) (n : ℕ) :
    L (↑n*p)=(n:K)*L p := by rw [← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]

lemma momentOdd (l : List I) (hl : l.Nodup) (m : Mass l.toFinset k d f)
    (bal : l.length+3^n=k+k) (bound : d < 3^n) (len : d ≤ l.length)
    (i : ℕ) (hi : i ≤ d) (odd : i%2=1) :
    moment f (el ((l.map X).map (·+1)) i)=0 := by
  have h := elBalance (I:=I) k i odd
  rw [affineEl] at h
  rw [affineEl,← (show moment f 0=0 by simp),← h]
  unfold trE
  rw [map_sum,map_sum]
  apply sum_congr rfl
  intro j hj
  have bj := mem_range.mp hj
  have u := m ∅ (empty_subset _) j (by simp;omega)
  simp only [sdiff_empty,empty_union,card_empty,Nat.sub_zero] at u
  rw [List.length_map,List.length_append,List.length_replicate,List.length_replicate,
    mapMulNat,mapMulNat,momEl _ l hl,u,elPad,repOneEl,
    show k+k-j=l.length-j+3^n by omega,chooseShift _ _ _ (by omega)]
  have v := mapMulNat (moment f) 1 (k.choose j)
  rw [mul_one,momOne] at v
  rw [v]

end Sect212
end
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211 Finset
noncomputable section
namespace Sect212
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {I : Type} [DecidableEq I] {U A B R : Finset I} {x : I} {d k n s t : ℕ} {f g : Finset I → K}

def aug (l : List I) (d : ℕ) : Set (P I) :=
  {p | (∃ x, p=H (X x)) ∨ (∃ i, i ≤ d ∧ i%2=1 ∧ p=el (l.map X) i)}

def trX (x : I) : P I := X x+1

lemma trEl (l : List I) (i : ℕ) :
    aeval trX (el (l.map X : List (P I)) i) = el ((l.map X).map (·+1)) i := by
  induction l generalizing i with
  | nil => cases i <;> simp [el]
  | cons x l ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.map_cons,el,map_add,map_mul,aeval_X,ih,trX]

lemma trSquare (f : Tab I) (x : I) : moment f (aeval trX (H (X x)))=0 := by
  rw [H,map_sub,map_one,map_pow,aeval_X,trX]
  have u : (X x+1 : P I)^2-1 = X x*(X x*1)-X x*1 := by
    linear_combination (X x:P I)*three
  rw [u,map_sub,momX,momX,momX,momOne,momOne,shift,shift,shift,insert_idem,sub_self]

/-- Sound against arbitrary dynamic PC lines including cancellations and remultiplications. -/
theorem augmentedSound [Fintype I] (l : List I) (hl : l.Nodup) (full : l.toFinset=univ)
    (bal : l.length+3^n=k+k) (bound : d+1 < 3^n) (bk : l.length ≤ k)
    (sz : 2*(d+1) ≤ l.length+1) {p : P I} (hp : Dv (aug l (d+1)) (d+1) p)
    (m : Mass univ k (d+1) f) :
    moment f (aeval trX p)=0 := by
  have u : (univ : Finset I).card=l.length := full ▸ List.toFinset_card_of_nodup hl
  induction hp generalizing f with
  | ax a _ =>
    rcases a with ⟨x,rfl⟩|⟨i,le,odd,rfl⟩
    · exact trSquare _ _
    rw [trEl]
    apply momentOdd l hl _ bal bound (by omega) i le odd
    rw [full];exact m
  | zero => simp
  | add _ _ ia ib => rw [map_add,map_add,ia m,ib m,zero_add]
  | smul c _ ih => rw [map_smul,map_smul,ih m,smul_zero]
  | @mulX i p _ deg ih =>
    by_cases z : p=0
    · simp [z]
    have hi := deg_of_mulX i z
    obtain ⟨g,mg,ag⟩ := extendMass (massShift m (mem_univ i) (by omega))
      (by omega) (by omega)
    have h := affineDeg trX (fun x => (totalDegree_add ..).trans (by simp)) p
    rw [map_mul,aeval_X,trX,add_mul,one_mul,map_add,momX,← momAgree ag _ (by omega),
      ih mg,ih m,zero_add]

end Sect212
end
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211 Finset
noncomputable section
namespace Sect212
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {I : Type} [DecidableEq I] {U A B R : Finset I} {x : I} {d k n s t : ℕ} {f g : Finset I → K}

lemma massNull (U : Finset I) (k d : ℕ) : Mass U k d 0 := by
  intro A h i hi
  simp [level]

lemma unmapX (l : List (P I)) (h : ∀ a ∈ l, ∃ x : I, X x=a) :
    ∃ t : List I, t.map X=l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons z l ih =>
    obtain ⟨x,rfl⟩ := h z (by simp)
    obtain ⟨t,rfl⟩ := ih (fun a m => h a (List.mem_cons_of_mem _ m))
    exact ⟨x::t,rfl⟩

lemma momDiff (f : Tab I) (x y : I) (p : P I) :
    moment f (aeval trX ((X x-X y)*p))=
    moment (shift f x - shift f y) (aeval trX p) := by
  rw [map_mul,map_sub,aeval_X,aeval_X,trX,trX,add_sub_add_right_eq_sub,sub_mul,
    map_sub,momX,momX]
  generalize aeval trX p = q
  induction q using MvPolynomial.induction_on' with
  | add _ _ u v => rw [map_add,map_add,map_add,← u,← v];ring
  | monomial a c => rw [momMo,momMo,momMo,Pi.sub_apply,mul_sub]

/-- A single normalized table can detect a prescribed product with value 1. -/
theorem seed {j : ℕ} {S : List (P I)} {p : P I} (pa : Pair S j p)
    (l : List I) (hl : l.Nodup) (seq : l.map X=S)
    (room : 2*j+1 ≤ l.length) (bk : l.length ≤ k) :
    ∃ f : Tab I, Mass l.toFinset k j f ∧ f ∅=1 ∧
      ∀ h : Tab I, (∀ A ⊆ l.toFinset, A.card ≤ j → h A=f A) →
        moment h (aeval trX p)=1 := by
  induction pa generalizing l k with
  | nil S =>
    refine ⟨fun _ => 1,mass0 _ _ _,rfl,?_⟩
    intro h e
    rw [map_one,momOne]
    exact e ∅ (empty_subset _) (by simp)
  | @step S T a b v j perm part ih =>
    subst S
    obtain ⟨l',e⟩ := unmapX _ (fun z m =>
      let ⟨i,_,q⟩ := List.mem_map.mp (perm.symm.subset m)
      ⟨i,q⟩)
    have z := (List.map_perm_map_iff X_injective).mp (perm.trans (List.Perm.of_eq e.symm))
    obtain ⟨x,t,rfl,rfl,eq⟩ := List.map_eq_cons_iff.mp e
    obtain ⟨y,u,rfl,rfl,eq'⟩ := List.map_eq_cons_iff.mp eq
    have rev : l.toFinset=(x::y::u).toFinset := by
      ext i;simp only [List.mem_toFinset,z.mem_iff]
    have du := z.nodup hl
    have len := z.length_eq
    simp only [List.length_cons] at len
    simp only [List.nodup_cons] at du
    let U := u.toFinset
    have hu : U.card=u.length := List.toFinset_card_of_nodup du.2.2
    have hx : x ∉ insert y U := by simpa [U] using du.1
    have hy : y ∉ U := by simpa [U] using du.2.1
    obtain ⟨f,m,o,r⟩ := ih u du.2.2 eq' (k:=k-1) (by omega) (by omega)
    change Mass U _ _ f at m
    obtain ⟨g,mg,ag⟩ := extendMass m (by omega) (by omega)
    have q := massCombine hy (massNull U (k-2) (j+1))
      (show Mass U (k-2+1) (j+1) g by rw [show k-2+1=k-1 by omega];exact mg) (by omega)
    rw [show k-2+1=k-1 by omega] at q
    have q' := massCombine hx q (massNull _ _ _) (by omega)
    rw [show k-1+1=k by omega] at q'
    rw [rev,List.toFinset_cons,List.toFinset_cons]
    refine ⟨_,q',?_,?_⟩
    · simp [combine,ag ∅ (empty_subset _) (by simp),o]
    intro h e
    rw [momDiff]
    apply r
    intro A sa c
    have aa : A ⊆ insert y U := Subset.trans sa (subset_insert _ _)
    have ay := miss hy sa
    have ax := miss hx aa
    have ax' : x ∉ insert y A := miss hx (insert_subset_insert y sa)
    rw [Pi.sub_apply,shift,shift,e (insert x A) (insert_subset_insert x aa)
      (by rw [card_insert_of_notMem ax];omega),
      e (insert y A) (Subset.trans (insert_subset_insert y sa) (subset_insert _ _))
        (by rw [card_insert_of_notMem ay];omega)]
    simp [combine,ax,ax',ay,ag A sa c]

end Sect212
end
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211 Finset
noncomputable section
namespace Sect212
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {I : Type} [DecidableEq I] {U A B R : Finset I} {x : I} {d k n s t : ℕ} {f g : Finset I → K}

def signed (f : Tab I) : Test I := (moment f).comp (aeval trX).toLinearMap

lemma balance (m : ℕ) (h : m%2=1) :
    ∃ k n : ℕ, m+3^n=k+k ∧ m < 3^n ∧ m ≤ k := by
  have gt : m < 3^m := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)
  have odd (i : ℕ) : 3^i%2=1 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ];omega
  have z := odd m
  exact ⟨(m+3^m)/2,m,by omega,gt,by omega⟩

/-- Full augmented single-ring lower bound. The separator is normalized and
    takes value 1 on an arbitrary prescribed matching, including the empty one. -/
theorem augmentedDual [Fintype I] (l : List I) (hl : l.Nodup) (full : l.toFinset=univ)
    {r j : ℕ} {p : P I} (len : l.length=2*r+1) (dj : j ≤ d+1)
    (bd : d ≤ r) (pa : Pair (l.map X) j p) :
    ∃ L : Test I, Kills (aug l (d+1)) (d+1) L ∧ L 1=1 ∧ L p=1 := by
  obtain ⟨k,n,b,strong,bk⟩ := balance l.length (by omega)
  have t := pairSize pa
  rw [List.length_map] at t
  obtain ⟨f,m,o,hit⟩ := seed pa l hl rfl (by omega) bk
  have u := List.toFinset_card_of_nodup hl
  obtain ⟨g,mg,ag⟩ := massLift m dj (by omega) (by omega)
  rw [full] at mg
  refine ⟨signed g,fun p hp => augmentedSound l hl full b (by omega) bk (by omega) hp mg,?_,
    hit g ag⟩
  change moment g (aeval trX 1)=1
  rw [map_one,momOne,ag ∅ (empty_subset _) (by simp),o]

theorem augmentedLower [Fintype I] (l : List I) (hl : l.Nodup) (full : l.toFinset=univ)
    {r j : ℕ} {p : P I} (len : l.length=2*r+1) (dj : j ≤ d+1)
    (bd : d ≤ r) (pa : Pair (l.map X) j p) :
    ¬ PC3Refutable (aug l (d+1)) (d+1) ∧ ¬ Dv (aug l (d+1)) (d+1) p := by
  obtain ⟨_,u,v,w⟩ := augmentedDual l hl full len dj bd pa
  exact ⟨fun hp => one_ne_zero (v.symm.trans (u _ hp)),
         fun hp => one_ne_zero (w.symm.trans (u _ hp))⟩

theorem fullPairUpper (l : List I) {r : ℕ} {p : P I}
    (len : l.length=2*r+1) (pa : Pair (l.map X) r p) :
    Dv (aug l (r+1)) (r+2) p := by
  have sg : Signs (aug l (r+1)) (r+2) (l.map X) := by
    intro a ha
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    have h : Low (X x : P I) := by simp [Low]
    exact ⟨h,.ax (.inl ⟨x,rfl⟩) ((hh h).trans (by omega))⟩
  have sum : Dv (aug l (r+1)) (r+2) (1*el (l.map X) 1) := by
    rw [one_mul]
    exact .ax (.inr ⟨1,by omega,by decide,rfl⟩) ((elDeg sg _).trans (by omega))
  have eq := drain sg pa (by rw [List.length_map,len]) sum (by simp)
  rwa [one_mul] at eq

theorem augmentedJump [Fintype I] (l : List I) (hl : l.Nodup) (full : l.toFinset=univ)
    {r : ℕ} {p : P I} (len : l.length=2*r+1) (pa : Pair (l.map X) r p) :
    ∃ L : Test I, Kills (aug l (r+1)) (r+1) L ∧ L 1=1 ∧ L p=1 ∧
      Dv (aug l (r+1)) (r+2) p ∧
      ¬ ∃ T : Test I, Kills (aug l (r+1)) (r+2) T ∧
        ∀ q : P I, q.totalDegree ≤ r → T q=L q := by
  obtain ⟨L,u,v,w⟩ := augmentedDual l hl full len (by omega : r ≤ r+1) le_rfl pa
  have up := fullPairUpper l len pa
  refine ⟨L,u,v,w,up,?_⟩
  rintro ⟨T,kill,agree⟩
  have deg : p.totalDegree ≤ r := by
    obtain ⟨_,exp⟩ := exprPair (List.Subset.refl _) pa (fun _ => 0)
    apply exp.deg (A:=(Set.univ : Set (P I))) (d:=2)
    intro a h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    have h : Low (X i : P I) := by simp [Low]
    exact ⟨h,.ax (Set.mem_univ _) (hh h)⟩
  exact one_ne_zero (w.symm.trans ((agree p deg).symm.trans (kill _ up)))

end Sect212
end
#check Sect212.oddCoeff
#print axioms Sect212.oddCoeff
#check Sect212.dropExceptPower
#print axioms Sect212.dropExceptPower
#check Sect212.powerCriterion
#print axioms Sect212.powerCriterion
#check Sect212.gapExists
#print axioms Sect212.gapExists
#check Sect212.allTargets
#print axioms Sect212.allTargets
#check Sect212.boundaryZero
#print axioms Sect212.boundaryZero
#check Sect212.boundaryRepr
#print axioms Sect212.boundaryRepr
#check Sect212.extendMass
#print axioms Sect212.extendMass
#check Sect212.massLift
#print axioms Sect212.massLift
#check Sect212.massShift
#print axioms Sect212.massShift
#check Sect212.momentOdd
#print axioms Sect212.momentOdd
#check Sect212.augmentedSound
#print axioms Sect212.augmentedSound
#check Sect212.seed
#print axioms Sect212.seed
#check Sect212.augmentedDual
#print axioms Sect212.augmentedDual
#check Sect212.augmentedLower
#print axioms Sect212.augmentedLower
#check Sect212.fullPairUpper
#print axioms Sect212.fullPairUpper
#check Sect212.augmentedJump
#print axioms Sect212.augmentedJump
end

-- source Next212
section

/-! Explicit target recurrence, a restriction on possible witnesses, and a
    numerical specialization of the conditional lifting step. -/
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211
noncomputable section
namespace Sect212
set_option maxHeartbeats 1500000

theorem gapUnique {r j t : ℕ} (h : Gap r j) (v : Gap r t) : j=t := by
  obtain ⟨n,a,_,b,c⟩ := h
  obtain ⟨m,x,_,y,z⟩ := v
  rcases lt_trichotomy n m with lt|eq|gt
  · have u := Nat.pow_le_pow_right (show 0 < 3 by decide) (show n+1 ≤ m by omega)
    rw [pow_succ] at u;omega
  · subst m;omega
  · have u := Nat.pow_le_pow_right (show 0 < 3 by decide) (show m+1 ≤ n by omega)
    rw [pow_succ] at u;omega

/-- The threshold is nondecreasing and moves by at most two. -/
theorem nextGap {r j : ℕ} (h : Gap r j) :
    let q := 2*r+1-2*j
    let b := 2*(r+1)+1-2*((r+1)/2)
    Gap (r+1) (if b < 3*q then j+1 else j+1-q) := by
  obtain ⟨n,a,u,b,c⟩ := h
  dsimp only
  split
  · exact ⟨n,by omega,by omega,by omega,by omega⟩
  · refine ⟨n+1,?_,?_,?_,?_⟩ <;> rw [pow_succ] <;> omega

theorem sevenGap : Gap 7 3 := by
  have m : Gap 6 5 := ⟨1,by decide,by decide,by decide,by decide⟩
  exact nextGap m

/-- If each summand identifies the ends of its omitted edge and kills each
    retained edge times p, then none can detect p in a valid full-graph sum. -/
theorem cutObstruction {V J : Type} [Fintype J] [DecidableEq J]
    {F : Set (P V)} {D : ℕ} (z : J → P V)
    (edges : ∀ i, Low (z i) ∧ Dv F D (H (z i)))
    (L : J → Test V) (valid : Kills F D (∑ i, L i))
    (p : P V) (bd : p.totalDegree+2 ≤ D)
    (cut : ∀ i j, L i (p*H (z j))=if i=j then -L i p else 0) :
    ∀ j, L j p=0 := by
  intro j
  have t := valid _ (times (edges j).2 p
    ((Nat.add_le_add (le_refl _) (hh (edges j).1)).trans bd))
  rw [LinearMap.sum_apply] at t
  simpa only [cut,Finset.sum_ite_eq',Finset.mem_univ,ite_true,neg_eq_zero] using t

theorem thirteenFlat
    (h : FlatStep (color3System (genMycielski 13 6)) 6)
    (n : ¬ PC3Refutable (color3System (genMycielski 13 6)) 6) :
    ¬ PC3Refutable (color3System (genMycielski 13 6)) 7 ∧
      PC3Refutable (color3System (genMycielski 13 6)) 8 :=
  ⟨flatLower h n,thirteenSix⟩

#check gapUnique
#print axioms gapUnique
#check nextGap
#print axioms nextGap
#check sevenGap
#print axioms sevenGap
#check cutObstruction
#print axioms cutObstruction
#check thirteenFlat
#print axioms thirteenFlat
end Sect212
end
end

-- source Parity212
section

/-! Two multiplications at a time. For odd budget d+2, all dynamic odd consequences
    can be generated from odd inputs and X times even inputs, feeding back only
    lines of degree at most d. No flatness assumption. -/
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211
noncomputable section
namespace Sect212
set_option maxHeartbeats 1500000
variable {V : Type} {F : Set (P V)} {d b : ℕ} {p q : P V}

def Par (p : P V) (b : ℕ) : Prop :=
  ∀ m ∈ p.support, m.toMultiset.card % 2 = b

lemma zpar (b) : Par (0:P V) b := by simp [Par]
lemma Par.add (a : Par p b) (c : Par q b) : Par (p+q) b := by
  classical
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h|h
  · exact a m h
  · exact c m h

lemma Par.sub (a : Par p b) (c : Par q b) : Par (p-q) b := by
  simpa [sub_eq_add_neg] using (a.add (b:=b) (show Par ((-1:K) • q) b from
    fun m h => c m (support_smul h)))

lemma Par.scale (a : Par p b) (c : K) : Par (c • p) b :=
  fun m h => a m (support_smul h)

lemma Par.shift (a : Par p b) (x : V) : Par (X x*p) (1-b) := by
  intro m h
  rw [support_X_mul] at h
  obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp h
  change (Finsupp.single x 1 + t).toMultiset.card%2=1-b
  have z := a t ht
  rw [Finsupp.toMultiset_add,Finsupp.toMultiset_single,one_nsmul,Multiset.card_add,
    Multiset.card_singleton]
  omega

lemma xp (x : V) (s : ℕ) : Par (X x^s : P V) (s%2) := by
  intro m h
  rw [support_X_pow,Finset.mem_singleton] at h
  subst m;simp [Finsupp.toMultiset_single]

lemma edgePar (x y : V) : Par (H (X x-X y) : P V) 0 := by
  have a : Par (X x-X y : P V) 1 :=
    (show Par (X x : P V) 1 by simpa using xp x 1).sub (by simpa using xp y 1)
  have c : Par (1:P V) 0 := by simpa using xp x 0
  rw [H,pow_two,sub_mul]
  exact ((a.shift x).sub (a.shift y)).sub c

def SplitInput (F : Set (P V)) := ∀ p ∈ F, Par p 0 ∨ Par p 1

lemma colorParity (G : SimpleGraph V) : SplitInput (color3System G) := by
  rintro _ (⟨x,rfl⟩|⟨x,y,_,rfl⟩)
  · exact .inr ((xp x 3).sub (by simpa using xp x 1))
  · exact .inl (edgePar x y)

lemma parBound (a : Par p b) (h : p.totalDegree ≤ d+1) (ne : (d+1)%2 ≠ b) :
    p.totalDegree ≤ d := by
  rw [totalDegree_eq] at h ⊢
  apply Finset.sup_le
  intro m hm
  have t := a m hm
  have z := (Finset.le_sup (f:=fun u : V →₀ ℕ => u.toMultiset.card) hm).trans h
  change m.toMultiset.card ≤ d
  change m.toMultiset.card ≤ d+1 at z
  omega

lemma disjointDeg (a : Par p 0) (c : Par q 1) : q.totalDegree ≤ (p+q).totalDegree := by
  rw [totalDegree_eq q]
  apply Finset.sup_le
  intro m h
  rw [totalDegree_eq (p+q)]
  suffices hx : m ∈ (p+q).support from Finset.le_sup (f := fun k : V →₀ ℕ => k.toMultiset.card) hx
  have u : m ∉ p.support := fun t => zero_ne_one ((a m t).symm.trans (c m h))
  rw [MvPolynomial.mem_support_iff] at h u ⊢
  have eq : (p+q).coeff m=p.coeff m+q.coeff m := rfl
  rw [eq,not_not.mp u,zero_add]
  exact h

lemma pureZero (a : Par p 0) (c : Par p 1) : p=0 := by
  by_contra t
  have nz : p.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simpa using t)
  obtain ⟨m,h⟩ := nz
  exact zero_ne_one ((a m h).symm.trans (c m h))

inductive OddLine (F : Set (P V)) (d : ℕ) : P V → Prop where
  | input {p : P V} : p ∈ F → Par p 1 → p.totalDegree ≤ d+2 → OddLine F d p
  | first (i : V) {p : P V} : p ∈ F → Par p 0 → p.totalDegree ≤ d+1 → OddLine F d (X i*p)
  | zero : OddLine F d 0
  | add {p q : P V} : OddLine F d p → OddLine F d q → OddLine F d (p+q)
  | scale (c : K) {p : P V} : OddLine F d p → OddLine F d (c • p)
  | feed (i j : V) {p : P V} : OddLine F d p → p.totalDegree ≤ d →
      OddLine F d (X i*(X j*p))

inductive EvenLine (F : Set (P V)) (d : ℕ) : P V → Prop where
  | input {p : P V} : p ∈ F → Par p 0 → p.totalDegree ≤ d+1 → EvenLine F d p
  | zero : EvenLine F d 0
  | add {p q : P V} : EvenLine F d p → EvenLine F d q → EvenLine F d (p+q)
  | scale (c : K) {p : P V} : EvenLine F d p → EvenLine F d (c • p)
  | feed (j : V) {p : P V} : OddLine F d p → p.totalDegree ≤ d → EvenLine F d (X j*p)

lemma xpDeg (x : V) (p : P V) : (X x*p).totalDegree ≤ p.totalDegree+1 :=
  (totalDegree_mul ..).trans (by rw [totalDegree_X,Nat.add_comm])

lemma OddLine.sound (a : OddLine F d p) : Par p 1 ∧ Dv F (d+2) p := by
  induction a with
  | input m v l => exact ⟨v,.ax m l⟩
  | @first i p m v l =>
    exact ⟨v.shift i,PC3Derivable.mulX i (.ax m (by omega)) ((xpDeg i p).trans (by omega))⟩
  | zero => exact ⟨zpar 1,.zero⟩
  | add _ _ a c => exact ⟨a.1.add c.1,a.2.add c.2⟩
  | scale r _ a => exact ⟨a.1.scale r,a.2.smul r⟩
  | @feed i j p _ l a =>
    have t := xpDeg j p
    exact ⟨(a.1.shift j).shift i,(a.2.mulX j (by omega)).mulX i
      ((xpDeg i _).trans (by omega))⟩

lemma EvenLine.sound (a : EvenLine F d p) : Par p 0 ∧ Dv F (d+2) p := by
  induction a with
  | input m v l => exact ⟨v,.ax m (by omega)⟩
  | zero => exact ⟨zpar 0,.zero⟩
  | add _ _ a c => exact ⟨a.1.add c.1,a.2.add c.2⟩
  | scale r _ a => exact ⟨a.1.scale r,a.2.smul r⟩
  | @feed j p h l =>
    exact ⟨h.sound.1.shift j,h.sound.2.mulX j ((xpDeg j p).trans (by omega))⟩

lemma EvenLine.next (a : EvenLine F d p) (i : V) : OddLine F d (X i*p) := by
  induction a with
  | input m v l => exact .first i m v l
  | zero => rw [mul_zero];exact .zero
  | add _ _ u v => rw [mul_add];exact .add u v
  | scale r _ u => rw [mul_smul_comm];exact .scale r u
  | feed j h l => exact .feed i j h l

theorem splitDerivation (f : SplitInput F) (o : d%2=1) (h : Dv F (d+2) p) :
    ∃ e u : P V, EvenLine F d e ∧ OddLine F d u ∧ p=e+u := by
  induction h with
  | ax m b =>
    rcases f _ m with a|a
    · exact ⟨_,0,.input m a (parBound a b (by omega)),.zero,(add_zero _).symm⟩
    · exact ⟨0,_,.zero,.input m a b,(zero_add _).symm⟩
  | zero => exact ⟨0,0,.zero,.zero,(add_zero _).symm⟩
  | add _ _ a b =>
    obtain ⟨e,u,v,w,rfl⟩ := a
    obtain ⟨g,t,z,y,rfl⟩ := b
    exact ⟨_,_,v.add z,w.add y,by ring⟩
  | smul c _ a =>
    obtain ⟨e,u,v,w,rfl⟩ := a
    exact ⟨_,_,v.scale c,w.scale c,smul_add ..⟩
  | @mulX i p _ l a =>
    by_cases z : p=0
    · exact ⟨0,0,.zero,.zero,by simp [z]⟩
    have b := deg_of_mulX i z
    obtain ⟨e,u,v,w,rfl⟩ := a
    have t := disjointDeg v.sound.1 w.sound.1
    have g := parBound (d:=d) w.sound.1 (by omega) (by omega)
    exact ⟨_,_,.feed i w g,v.next i,by ring⟩

theorem oddIff (f : SplitInput F) (o : d%2=1) (a : Par p 1) :
    Dv F (d+2) p ↔ OddLine F d p := by
  refine ⟨fun h => ?_,fun h => h.sound.2⟩
  obtain ⟨e,u,v,w,rfl⟩ := splitDerivation f o h
  have b := a.sub w.sound.1
  rw [add_sub_cancel_right] at b
  rwa [pureZero v.sound.1 b,zero_add]

theorem sevenOdd {G : SimpleGraph V} (a : Par p 1) :
    Dv (color3System G) 7 p ↔ OddLine (color3System G) 5 p :=
  oddIff (colorParity _) (by decide) a

theorem refuteIff (f : SplitInput F) (o : d%2=1) (v : V) :
    PC3Refutable F (d+2) ↔ EvenLine F d 1 := by
  refine ⟨fun h => ?_,fun h => h.sound.2⟩
  obtain ⟨e,u,a,b,t⟩ := splitDerivation f o h
  have c : Par (1:P V) 0 := by simpa using xp v 0
  have z := c.sub a.sound.1
  rw [t,add_sub_cancel_left] at z
  rw [t,pureZero z b.sound.1,add_zero]
  exact a

#check splitDerivation
#print axioms splitDerivation
#check oddIff
#print axioms oddIff
#check sevenOdd
#print axioms sevenOdd
#check refuteIff
#print axioms refuteIff
end Sect212
end
end

-- source MainTheorems
section

/-! Public entry point. Finite certificate hypotheses remain explicit.
No executable return value is introduced as an axiom. -/
open PEqualNP.ProofComplexity
namespace MycielskiPaper

theorem uniform (k r : ℕ) (size : 3 ≤ k) (odd : k % 2 = 1) (pos : 1 ≤ r) :
    PC3Refutable (color3System (genMycielski k r)) (r + 2) :=
  Sect211.allLayers k r size odd pos

theorem sixRange (lower :
    ¬ PC3Refutable (color3System (genMycielski 13 6)) 6) :
    ¬ PC3Refutable (color3System (genMycielski 13 6)) 6 ∧
    PC3Refutable (color3System (genMycielski 13 6)) 8 :=
  ⟨lower, Sect211.thirteenSix⟩

#print axioms uniform
#print axioms sixRange
#print axioms Section208.exactDegree
#print axioms Sect210.threshold
#print axioms Sect211.allLayers
#print axioms Sect212.allTargets
#print axioms Sect212.augmentedJump
#print axioms Sect212.filteredExtension
#print axioms Sect212.sevenOdd
end MycielskiPaper
end

