import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 107b:12. Rav Huna transmits Rav’s rule permitting refusal of maintenance together with refusal of work.
MODEL: Compare exercise of this option to the ordinary paired arrangement, treating the two as exclusive for this test. Other routes to support or exemption are outside scope.
-/
namespace Talmud.MaintenanceOptOut
open Catalog

def test (v w : Person) (o m s : Prop) := v=«rav-huna» ∧ w=«rav» ∧ ((o → ¬m ∧ ¬s) ∧ (¬o → m ∧ s))

theorem criterion (o m s : Prop) (h : test «rav-huna» «rav» o m s) :
    (m ↔ s) ∧ (¬s ↔ o) := by
  simp [test,«rav-huna»,«rav»] at * <;> grind

theorem boundary (o m s : Prop) (h : test «rav-huna» «rav» o m s) :
    test «rav-huna» «rav» (¬o) (¬m) (¬s) ∧ ¬test «rav-huna» «rav» (¬o) m s := by
  simp [test,«rav-huna»,«rav»] at * <;> grind

end Talmud.MaintenanceOptOut
