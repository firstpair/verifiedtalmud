import VerifiedTalmud.Catalog

namespace Talmud.HolidayShaving
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 3:5:4.
MODELING: Represent Huna's contingent and Yohanan's unconditional permission following the festival. Compare with the reported instruction without assuming its unstated circumstances. -/

def huna (p : Person) (eve : Prop) (allowed : Prop) := p=«rav-huna» ∧ (allowed ↔ eve)

def yohanan (p : Person) (allowed : Prop) := p=«rabbi-yochanan-b-napacha» ∧ allowed

theorem whenThePrecedentSelects (eve : Prop) (allowed : Prop) : yohanan «rabbi-yochanan-b-napacha» allowed ∧ ¬huna «rav-huna» eve allowed ↔ allowed ∧ ¬eve := by
  unfold huna yohanan at *
  grind

theorem positiveEvidenceUnderUncertainty (eve : Prop) (allowed : Prop) : yohanan «rabbi-yochanan-b-napacha» allowed → ¬(huna «rav-huna» True allowed ∧ huna «rav-huna» False allowed) ∧ (huna «rav-huna» eve allowed ↔ eve) := by
  unfold huna yohanan at *
  grind

end Talmud.HolidayShaving
