import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 87b:6-8. Rav Yehuda reports Shmuel’s red appearance criterion, whose significance for susceptibility emerges with spontaneously mixed rainwater.
MODEL: Compare the blood route to the independent water route. In the latter, deliberate use supplies significance even to rainwater. Model these two sufficient routes only.
-/
namespace Talmud.RainwaterSignificance
open Catalog

def test (v w : Person) (h r d : Prop) := v=«rav-yehudah-b-yechezkel» ∧ w=«shmuel-(amora)» ∧ (h ∨ ¬r ∨ d)

theorem criterion (h r d : Prop) :
    test «rav-yehudah-b-yechezkel» «shmuel-(amora)» h r d ∧ ¬test «rav-yehudah-b-yechezkel» «shmuel-(amora)» False r d ↔ h ∧ r ∧ ¬d := by
  simp [test,«rav-yehudah-b-yechezkel»,«shmuel-(amora)»] at * <;> grind

theorem boundary (h r d : Prop) :
    (test «rav-yehudah-b-yechezkel» «shmuel-(amora)» h r d ↔ test «rav-yehudah-b-yechezkel» «shmuel-(amora)» h r (¬d)) ↔ h ∨ ¬r := by
  simp [test,«rav-yehudah-b-yechezkel»,«shmuel-(amora)»] at * <;> grind

end Talmud.RainwaterSignificance
