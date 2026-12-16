import Upper209
import Transfer209
/-! Direct re-import in a fresh process. The last two large-instance results
    retain the degree-five non-refutation as a visible hypothesis. -/
open PEqualNP.ProofComplexity

#check Boxes209.unsat771
#check Boxes209.unsat214
#check Balance209.rateFull
#check Balance209.tableFair
#check Research209.extension_iff
#check Research209.all_extend_iff
#check Research209.stable_iff
#check Research209.failsFourToSix
#check Research209.Column.gm4
#check Research209.exactFour
#check Research209.six_family
#check Research209.pinned94
#check PEqualNP.Outside.L_pcx_762

#print axioms Boxes209.impossible
#print axioms Boxes209.identical771
#print axioms Boxes209.identical214
#print axioms Boxes209.size771
#print axioms Boxes209.size214
#print axioms Boxes209.unsat771
#print axioms Boxes209.unsat214
#print axioms Balance209.localBound
#print axioms Balance209.weight
#print axioms Balance209.rate
#print axioms Balance209.rateFull
#print axioms Balance209.symmetric
#print axioms Balance209.size
#print axioms Balance209.tableLegal
#print axioms Balance209.tableFair
#print axioms Balance209.tableEdge
#print axioms Balance209.tableCore
#print axioms Balance209.tight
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
