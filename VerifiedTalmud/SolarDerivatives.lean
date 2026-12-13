import VerifiedTalmud.Catalog

namespace Talmud.SolarDerivatives
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 3:3:6.
MODELING: Compare the two heat accounts with the independent furrow objection. Assume the cases are restricted to these heat sources. -/

def there (sun : Prop) (furrow : Prop) := sun ∧ ¬furrow

def hereRule (sun : Prop) (derivative : Prop) (furrow : Prop) := (sun ∨ derivative) ∧ ¬furrow

theorem isolatingDerivativeHeat (sun : Prop) (derivative : Prop) (furrow : Prop) : ¬(there sun furrow ↔ hereRule sun derivative furrow) ↔ derivative ∧ ¬sun ∧ ¬furrow := by
  unfold there hereRule at *
  grind

theorem forceOfObjection (sun : Prop) (derivative : Prop) (furrow : Prop) : sun ∨ derivative → (¬there sun furrow ∧ ¬hereRule sun derivative furrow ↔ furrow) := by
  unfold there hereRule at *
  grind

end Talmud.SolarDerivatives
