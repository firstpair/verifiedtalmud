import VerifiedTalmud.Catalog

namespace Talmud.ComplementaryCorrals
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 2:5:3.
MODELING: Compare Zeira and La’s transmissions about carrying in the second as complement to the first. Three marks the three-corral example. Do not normalize the exceptional size phrasing. -/

def zeira (p : Person) (allowed : Prop) := p=«rav-zera» ∧ allowed

def other (three : Prop) (allowed : Prop) := allowed ↔ three

theorem jointCase (three : Prop) (allowed : Prop) : zeira «rav-zera» allowed ∧ other three allowed ↔ allowed ∧ three := by
  unfold zeira other at *
  grind

theorem disagreementDetector (three : Prop) (allowed : Prop) : ¬(zeira «rav-zera» allowed ↔ other three allowed) ↔ ¬three := by
  unfold zeira other at *
  grind

end Talmud.ComplementaryCorrals
