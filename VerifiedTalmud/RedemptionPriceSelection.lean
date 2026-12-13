import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 20b:4-6. Rav Nahman bar Yitzhak reads the two verses as favoring the lower of acquisition and current valuation.
MODEL: Compare integral rates for the same service interval, with no rounding. Test the rejected year-count rule on the examples of four remaining and two remaining.
-/
namespace Talmud.RedemptionPriceSelection
open Catalog

def test (v : Person) (a c p : Nat) := v=«rav-nahman-b-yitzhak» ∧ (((a≤c ∧ p=a) ∨ (c≤a ∧ p=c)))

theorem criterion (a c p : Nat) (q : test «rav-nahman-b-yitzhak» a c p) :
    (4*p=4*a ↔ a≤c) ∧ (2*p=2*c ↔ c≤a) := by
  simp [test] at * <;> grind

theorem boundary (a c p : Nat) (q : test «rav-nahman-b-yitzhak» a c p) :
    (4*p<4*a ↔ 2*p=2*c ∧ a≠c) ∧ (2*p<2*c ↔ 4*p=4*a ∧ a≠c) := by
  simp [test] at * <;> grind

end Talmud.RedemptionPriceSelection
