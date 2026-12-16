import Seed210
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
