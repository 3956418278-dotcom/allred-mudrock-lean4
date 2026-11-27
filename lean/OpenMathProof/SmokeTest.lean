import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

namespace OpenMathProof

/-- Smoke test: 2 is prime and `2 + 2 = 4`. -/
theorem smoke_test : Nat.Prime 2 ∧ 2 + 2 = 4 := by
  exact ⟨Nat.prime_two, by norm_num⟩

/-- Smoke test using `omega` on natural numbers. -/
theorem smoke_test_add_comm (a b : ℕ) : a + b = b + a := by
  omega

#print axioms smoke_test
#print axioms smoke_test_add_comm

end OpenMathProof
