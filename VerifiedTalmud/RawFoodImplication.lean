import VerifiedTalmud.Catalog

namespace Talmud.RawFoodImplication
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 2:8:13.
MODELING: Read רב הונא in the last clause. The English shortens this to Rav. Encode the raw-edibility implication, without assuming its converse for the preceding examples. -/

def foodRule (p : Person) (raw : Prop) (barred : Prop) (eruv : Prop) := p=«rav-huna» ∧ (raw → ¬barred ∧ eruv)

theorem eitherDefectSuffices (raw : Prop) (barred : Prop) (eruv : Prop) : foodRule «rav-huna» raw barred eruv → barred ∨ ¬eruv → ¬raw := by
  unfold foodRule at *
  grind

theorem insufficientDiagnostic (barred : Prop) (eruv : Prop) : ¬barred → eruv → foodRule «rav-huna» True barred eruv ∧ foodRule «rav-huna» False barred eruv := by
  unfold foodRule at *
  grind

end Talmud.RawFoodImplication
