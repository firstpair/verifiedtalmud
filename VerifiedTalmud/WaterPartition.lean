import VerifiedTalmud.Catalog

namespace Talmud.WaterPartition
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 3:8:3.
MODELING: Use the attributed water case to test the earlier limitation of dispute to a vessel barrier. Do not assign the contested identity in the earlier formula. -/

def covers (p : Person) (vessels water : Prop) := p=«rav-zera» ∧ (vessels ∨ water)

theorem gap (v w : Prop) : covers «rav-zera» v w ∧ ¬v ↔ w ∧ ¬v := by
  unfold covers at *
  grind

theorem agreement (w : Prop) : covers «rav-zera» True w ↔ covers «rav-zera» True (¬w) := by
  unfold covers at *
  grind

end Talmud.WaterPartition
