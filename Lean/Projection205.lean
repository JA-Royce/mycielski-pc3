import Std
namespace Merge205
abbrev Col := Bool × Bool
def black : Col := (false,false)
def diff (p q : Col) : Col := (p.1 ^^ q.1,p.2 ^^ q.2)
end Merge205

namespace Merge205

/-- Four actual ordinary clauses for d = a XOR b. -/
def xorClauses (a b d : Bool) : Bool :=
  (a || b || !d) && (a || !b || d) && (!a || b || d) && (!a || !b || !d)

def edgeClauses (a b d : Col) : Prop :=
  xorClauses a.1 b.1 d.1 = true ∧ xorClauses a.2 b.2 d.2 = true ∧ (d.1 || d.2) = true

private theorem edgeClauses_spec : ∀ a b d : Col,
    edgeClauses a b d ↔ a ≠ b ∧ d = diff a b := by
  rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩
  unfold edgeClauses
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

private theorem nonzero_clause (c : Col) : (c.1 || c.2) = true ↔ c ≠ black := by
  obtain ⟨a,b⟩ := c; cases a <;> cases b <;> decide

/-- Each edge has its own pair of auxiliary difference bits. The original vertex
assignment is fixed on both sides, so this proves equality of the projected model sets. -/
theorem coloring_CNF_projection (left right : E → V) (f : V → Col) :
    (∃ aux : E → Col, (∀ v, ((f v).1 || (f v).2) = true) ∧
      ∀ e, edgeClauses (f (left e)) (f (right e)) (aux e)) ↔
    (∀ v, f v ≠ black) ∧ ∀ e, f (left e) ≠ f (right e) := by
  constructor
  · rintro ⟨aux,pins,edges⟩
    exact ⟨fun v => (nonzero_clause _).1 (pins v),fun e => ((edgeClauses_spec ..).1 (edges e)).1⟩
  · rintro ⟨pins,edges⟩
    exact ⟨fun e => diff (f (left e)) (f (right e)),fun v => (nonzero_clause _).2 (pins v),
      fun e => (edgeClauses_spec ..).2 ⟨edges e,rfl⟩⟩

end Merge205
