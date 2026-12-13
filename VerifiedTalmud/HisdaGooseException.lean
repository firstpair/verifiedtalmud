import VerifiedTalmud.Catalog

namespace Talmud.HisdaGooseException
open Catalog

/- SOURCE: Shabbat 128a:19.
MODELING: Contrast an unqualified restriction attributed to Hisda with the answer based on present usability. Assume the narrated movement is treated as permitted in the challenge. -/

def record (p : Person) (moved : Prop) (allowed : Prop) := p=«rav-chisda» ∧ moved ∧ (moved → allowed)

def limited (usable : Prop) (allowed : Prop) := ¬usable → ¬allowed

theorem inferringUsability (usable : Prop) (moved : Prop) (allowed : Prop) : record «rav-chisda» moved allowed → limited usable allowed → usable ∧ allowed := by
  unfold record limited at *
  grind

theorem noNeedToDenyTheReport (usable : Prop) (moved : Prop) (allowed : Prop) : record «rav-chisda» moved allowed → usable → limited usable allowed ∧ ¬(moved → ¬allowed) := by
  unfold record limited at *
  grind

end Talmud.HisdaGooseException
