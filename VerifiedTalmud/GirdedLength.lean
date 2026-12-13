import VerifiedTalmud.Catalog

namespace Talmud.GirdedLength
open Catalog

/- SOURCE: Zevachim 18b:2–6.
MODELING: Consider intact garments made too long or too short. A belt can take up excess but cannot supply missing cloth. Compare Samuel with Zeira’s reading of Rav. -/

def fit (p : Person) excess (corrected : Prop) :=
 (p=«shmuel-(amora)» ∧ (excess)) ∨ (p=rav ∧ (excess ∧ corrected))

theorem contrast excess (corrected : Prop) : fit «shmuel-(amora)» excess corrected ∧ ¬fit rav excess corrected ↔ excess ∧ ¬corrected := by
  have ne : «shmuel-(amora)» ≠ rav := by decide
  unfold fit; grind

theorem intersection excess (corrected : Prop) : fit «shmuel-(amora)» excess corrected ∧ fit rav excess corrected ↔ excess ∧ corrected := by
  have ne : «shmuel-(amora)» ≠ rav := by decide
  unfold fit; grind

end Talmud.GirdedLength
