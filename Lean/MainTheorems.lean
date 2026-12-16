import AuditPC
import Audit210
import Next212
import Parity212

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
