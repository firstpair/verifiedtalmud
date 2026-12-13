import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 26b:5-6. Rabbi Meir’s threshold for the fine is contrasted with the Sages’ earlier one.
MODEL: Use ordered time units with the Sages’ threshold a no later than the first maturity marker b and full maturity c. Model only the stated eligibility window.
-/
namespace Talmud.FineEligibilityInterval
open Catalog

def test (v : Person) (r : Prop) (a b c t : Nat) := v=«rabbi-meir» ∧ (a≤b ∧ b≤c ∧ t<c ∧ (r ∧ b≤t ∨ ¬r ∧ a≤t))

theorem criterion (a b c t : Nat) :
    test «rabbi-meir» False a b c t ∧ ¬test «rabbi-meir» True a b c t ↔ a≤t ∧ t<b ∧ b≤c := by
  simp [test] at * <;> grind

theorem boundary (a b c t : Nat) (q : test «rabbi-meir» True a b c t) :
    test «rabbi-meir» False a b c t ∧ (c-a)-(c-b)=b-a := by
  simp [test] at * <;> grind

end Talmud.FineEligibilityInterval
