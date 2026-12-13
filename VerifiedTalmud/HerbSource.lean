import VerifiedTalmud.Catalog

namespace Talmud.HerbSource
open Catalog

/- SOURCE: Pesachim 120a:6–8.
MODELING: Classify the two contemporary observances by Torah status only. Neither view dispenses with the rabbinic requirement. Distinguish the independent verse from an application to unavailable participants while the Temple stood. -/

def torah (p : Person) (matza : Prop) :=
 (p=rava ∧ (matza)) ∨ (p=«rav-aha-b-yaakov» ∧ (False))

theorem contrast (matza : Prop) : torah rava matza ∧ ¬torah «rav-aha-b-yaakov» matza ↔ matza := by
  have ne : rava ≠ «rav-aha-b-yaakov» := by decide
  unfold torah; grind

theorem intersection (matza : Prop) : ¬torah rava matza ∧ ¬torah «rav-aha-b-yaakov» matza ↔ ¬matza := by
  have ne : rava ≠ «rav-aha-b-yaakov» := by decide
  unfold torah; grind

end Talmud.HerbSource
