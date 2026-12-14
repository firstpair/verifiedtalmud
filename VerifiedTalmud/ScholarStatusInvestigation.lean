import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 47b:7. Rava criticizes the exclusion from zimmun and two versions account for eligibility.
MODEL: Compare actual service to scholars with hearing their teachings and reviewing them. Restrict to the reported dispute without generalizing eligibility.
-/
namespace Talmud.ScholarStatusInvestigation
open Catalog

def test (v w : Person) (s h r : Prop) := v=«rami-b-hama» ∧ w=«rava» ∧ (s ∨ h ∧ r)

theorem criterion (s h r : Prop) :
    test «rami-b-hama» «rava» s h r ∧ ¬test «rami-b-hama» «rava» s False r ↔ ¬s ∧ h ∧ r := by
  simp [test,«rami-b-hama»,«rava»] at * <;> grind

theorem boundary (s h r : Prop) :
    test «rami-b-hama» «rava» False h r ∧ test «rami-b-hama» «rava» s False False ↔ s ∧ h ∧ r := by
  simp [test,«rami-b-hama»,«rava»] at * <;> grind

end Talmud.ScholarStatusInvestigation
