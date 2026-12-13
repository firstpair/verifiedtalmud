import VerifiedTalmud.Catalog

namespace Talmud.OverseasAllowance
open Catalog

/- SOURCE: Ketubot 48a:6–8.
MODELING: In the voluntary departure case compare exclusions of charity and adornment only. Count denial of at least one requested item. -/

def denies (p : Person) (charity : Prop) (adornment : Prop) :=
 (p=«rav-chisda» ∧ (charity ∨ adornment)) ∨ (p=«rav-yosef-b-chiyya» ∧ (charity))

theorem contrast (charity : Prop) (adornment : Prop) : denies «rav-chisda» charity adornment ∧ ¬denies «rav-yosef-b-chiyya» charity adornment ↔ adornment ∧ ¬charity := by
  have ne : «rav-chisda» ≠ «rav-yosef-b-chiyya» := by decide
  unfold denies; grind

theorem intersection (charity : Prop) (adornment : Prop) : denies «rav-chisda» charity adornment ∧ denies «rav-yosef-b-chiyya» charity adornment ↔ charity := by
  have ne : «rav-chisda» ≠ «rav-yosef-b-chiyya» := by decide
  unfold denies; grind

end Talmud.OverseasAllowance
