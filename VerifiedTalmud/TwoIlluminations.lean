import VerifiedTalmud.Catalog

namespace Talmud.TwoIlluminations
open Catalog

/- SOURCE: Pesachim 68a:16–17.
MODELING: Encode two independent coordinates for the contrasting prophecies. Hisda separates eras. The response under Shmuel keeps the same era and separates camps. -/

def separates (p : Person) (era camp : Prop) :=
 (p=«rav-chisda» ∧ era) ∨ (p=«shmuel-(amora)» ∧ ¬era ∧ camp)

theorem either (e c : Prop) : separates «rav-chisda» e c ∨ separates «shmuel-(amora)» e c ↔ e ∨ c := by
  have ne : «rav-chisda» ≠ «shmuel-(amora)» := by decide
  unfold separates; grind

theorem disjoint (e c : Prop) : ¬(separates «rav-chisda» e c ∧ separates «shmuel-(amora)» e c) := by
  have ne : «rav-chisda» ≠ «shmuel-(amora)» := by decide
  unfold separates; grind

end Talmud.TwoIlluminations
