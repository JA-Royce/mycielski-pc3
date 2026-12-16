import PC208
import Winding208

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
