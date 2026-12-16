import Projection205
import ColorPair207

namespace ColorPair207

abbrev GraphEdge := {e : Nat × Nat // e ∈ edges}

def source (e : GraphEdge) : Fin 11 := ⟨e.val.1, (edge_bounds _ e.property).1⟩
def target (e : GraphEdge) : Fin 11 := ⟨e.val.2, (edge_bounds _ e.property).2⟩

def decodeColor : Merge205.Col → Color
  | (false,true) => 0
  | (true,false) => 1
  | (true,true) => 2
  | (false,false) => 0

private theorem decode_reflects : ∀ p q : Merge205.Col,
    p ≠ Merge205.black → q ≠ Merge205.black → decodeColor p = decodeColor q → p = q := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The project's ordinary vertex / XOR / nonzero clauses are jointly unsatisfiable
on this graph, using the already verified projection theorem of section 205. -/
theorem projected_CNF_unsat : ¬ ∃ f : Fin 11 → Merge205.Col, ∃ aux : GraphEdge → Merge205.Col,
    (∀ v, ((f v).1 || (f v).2) = true) ∧
    ∀ e, Merge205.edgeClauses (f (source e)) (f (target e)) (aux e) := by
  rintro ⟨f,hf⟩
  obtain ⟨pins, different⟩ := (Merge205.coloring_CNF_projection source target f).mp hf
  apply finite_no_three_coloring
  refine ⟨fun v => decodeColor (f v), ?_⟩
  intro u v ha he
  have heq := decode_reflects _ _ (pins u) (pins v) he
  rcases Bool.or_eq_true_iff.mp ha with h | h
  · let e : GraphEdge := ⟨(u.val,v.val), List.contains_iff_mem.mp h⟩
    exact different e heq
  · let e : GraphEdge := ⟨(v.val,u.val), List.contains_iff_mem.mp h⟩
    exact different e heq.symm
end ColorPair207
