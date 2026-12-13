import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 5:8:3. The hypothetical filling reported by Rabbi Isaac bar Nahman supports fitness for residence without actual residents.
MODEL: Assume occupancy entails fitness. Compare the occupancy condition to the wider possibility test, restricted to otherwise qualifying structures.
-/
namespace Talmud.TowerRoofFitness
open Catalog

def test (v : Person) (o f r : Prop) := v=«rabbi-yitzhak-b-nahman» ∧ ((o → f) ∧ f ∧ (r → o))

theorem criterion (o f : Prop) :
    test «rabbi-yitzhak-b-nahman» o f False ∧ ¬test «rabbi-yitzhak-b-nahman» o f True ↔ ¬o ∧ f := by
  simp [test] at * <;> grind

theorem boundary (o f : Prop) (h : test «rabbi-yitzhak-b-nahman» o f False) :
    test «rabbi-yitzhak-b-nahman» True f True ∧ test «rabbi-yitzhak-b-nahman» False f False ∧ ¬test «rabbi-yitzhak-b-nahman» False f True := by
  simp [test] at * <;> grind

end Talmud.TowerRoofFitness
