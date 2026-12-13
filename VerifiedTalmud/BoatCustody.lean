import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 34b:1-2. Rav Huna and Rav Yehuda disagree on seizure. Rav Pappa and Rav Yehuda disagree on release after proof fails.
MODEL: Compose the two rulings as independent choices. Fix no witnesses found and a request for release.
-/
namespace Talmud.BoatCustody
open Catalog

def test (v : Person) (release : Person) (held : Prop) := (held ∨ v=«rav-huna») ∧ release≠«rav-pappa»

theorem persistence (h : Prop) :
    (test «rav-yehudah-b-yechezkel» «rav-yehudah-b-yechezkel» h ↔ h) ∧ test «rav-huna» «rav-yehudah-b-yechezkel» h ∧ ¬test «rav-huna» «rav-pappa» h := by
  simp [test,«rav-huna»,«rav-yehudah-b-yechezkel»,«rav-pappa»] at * <;> grind

theorem visibility (h : Prop) (r : Person) :
    (test «rav-huna» r h ↔ test «rav-yehudah-b-yechezkel» r h) ↔ h ∨ r=«rav-pappa» := by
  simp [test,«rav-huna»,«rav-yehudah-b-yechezkel»,«rav-pappa»] at * <;> grind

end Talmud.BoatCustody
