import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 44b:8. Rava locates the consequence of a disputed classification in exemption from a concurrent commandment.
MODEL: Encode his obligatory and discretionary consensus cases and the disputed intermediate case. The reading flag treats that case as a mitzva. Assume mutually exclusive classes and an actual competing obligation.
-/
namespace Talmud.CompetingObligationImpact
open Catalog

def test (v : Person) (o m i d : Prop) := v=«rava» ∧ (¬(o ∧ m) ∧ i ∧ (o ∨ m ∧ d))

theorem criterion (o m i : Prop) :
    (test «rava» o m i True ∧ ¬test «rava» o m i False) ↔ i ∧ m ∧ ¬o := by
  simp [test] at * <;> grind

theorem boundary (o m d : Prop) (q : ¬(o ∧ m)) :
    (test «rava» o m True d ∧ test «rava» o m True (¬d)) ↔ o := by
  simp [test] at * <;> grind

end Talmud.CompetingObligationImpact
