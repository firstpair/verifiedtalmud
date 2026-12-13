import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 90a:3. Rav Pappa’s exception for familiar small measures answers the objection from a half-tomen and an ukla.
MODEL: Use units of one eightieth kav so the capacities are five and four. Scale both by the same positive unit size. Compare two possible baselines for the relative gap, without inferring an actual error rate.
-/
namespace Talmud.SmallMeasureDenominators
open Catalog

def test (v : Person) (u a b : Nat) := v=«rav-pappa» ∧ (0<u ∧ a=5*u ∧ b=4*u)

theorem criterion (u a b : Nat) (q : test «rav-pappa» u a b) :
    4*(a-b)=b ∧ 5*(a-b)=a := by
  simp [test] at * <;> grind

theorem boundary (u a b k : Nat) (q : test «rav-pappa» u a b) :
    a≤b+k ∧ b+k<2*b ↔ u≤k ∧ k<4*u := by
  simp [test] at * <;> grind

end Talmud.SmallMeasureDenominators
