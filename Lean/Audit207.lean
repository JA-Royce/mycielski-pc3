import ColorPair207
import PairCNF207
#print axioms ColorPair207.projected_CNF_unsat
#print axioms ColorPair207.pairwise_counterexample
#print axioms ColorPair207.no_joint_support
#print axioms ColorPair207.vertex_pair_profiles
#print axioms ColorPair207.finite_no_three_coloring
#check ColorPair207.pairwise_counterexample
example : (ColorPair207.edges.eraseDups).length = 20 := by decide +kernel
example : ColorPair207.outcomes.length = 30 := ColorPair207.coverage.1
