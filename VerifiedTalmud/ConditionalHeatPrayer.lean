import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 24b:12-13. The prayer reported in Rav Yehuda’s name is read conditionally if the year is hot.
MODEL: Compare a request for heat and rain with the corrected conditional request for rain and dew in a hot year. Test propositional content alone.
-/
namespace Talmud.ConditionalHeatPrayer
open Catalog

def test (v : Person) (b h r d : Prop) := v=«rav-yehudah-b-yechezkel» ∧ (((b ∧ h ∧ r) ∨ ¬b ∧ (h → r ∧ d)))

theorem criterion (h r d : Prop) :
    test «rav-yehudah-b-yechezkel» False h r d ∧ ¬test «rav-yehudah-b-yechezkel» True h r d ↔ ¬h := by
  simp [test] at * <;> grind

theorem boundary (h r d : Prop) :
    test «rav-yehudah-b-yechezkel» True h r d ∧ ¬test «rav-yehudah-b-yechezkel» False h r d ↔ h ∧ r ∧ ¬d := by
  simp [test] at * <;> grind

end Talmud.ConditionalHeatPrayer
