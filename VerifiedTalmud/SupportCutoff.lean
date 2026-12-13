import VerifiedTalmud.Catalog

namespace Talmud.SupportCutoff
open Catalog

/- SOURCE: Ketubot 54a:8–10.
MODELING: The Gemara’s inferences from Hisda and Yosef about a widow’s maintenance, before the conclusion favoring a court claim instead. -/

def withdraw (p : Person) conduct (adornment : Prop) :=
 (p=«rav-chisda» ∧ (conduct ∨ adornment)) ∨ (p=«rav-yosef-b-chiyya» ∧ (adornment))

theorem contrast conduct (adornment : Prop) : withdraw «rav-chisda» conduct adornment ∧ ¬withdraw «rav-yosef-b-chiyya» conduct adornment ↔ conduct ∧ ¬adornment := by
  have ne : «rav-chisda» ≠ «rav-yosef-b-chiyya» := by decide
  unfold withdraw; grind

theorem intersection conduct (adornment : Prop) : withdraw «rav-yosef-b-chiyya» conduct adornment ∧ withdraw «rav-chisda» conduct adornment ↔ adornment := by
  have ne : «rav-chisda» ≠ «rav-yosef-b-chiyya» := by decide
  unfold withdraw; grind

end Talmud.SupportCutoff
