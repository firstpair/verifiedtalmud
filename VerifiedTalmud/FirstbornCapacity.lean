import VerifiedTalmud.Catalog

namespace Talmud.FirstbornCapacity
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 8:4:1–2.
MODELING: Compare the express inheritance form with an explicit gift in the Mishnah's case of equalization. Use the distinction between power and permission without treating effectiveness as permission. -/

def test (redistribution : Prop) (gift : Prop) (valid : Prop) := redistribution → (valid ↔ gift)

theorem effectiveDeparture (redistribution : Prop) (gift : Prop) (valid : Prop) : test redistribution gift valid → valid → ¬gift → ¬redistribution := by
  unfold test at *
  grind

theorem changingForm (redistribution : Prop) (gift : Prop) (valid : Prop) : test redistribution gift valid → redistribution → ∀ b : Prop, test redistribution (¬gift) b → (b ↔ ¬valid) := by
  unfold test at *
  grind

end Talmud.FirstbornCapacity
