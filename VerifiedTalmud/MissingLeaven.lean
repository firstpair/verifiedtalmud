import VerifiedTalmud.Catalog

namespace Talmud.MissingLeaven
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 1:3:4.
MODELING: Formalize the initial rule and its restriction to the affected house. Leave the later argument about animals separate. -/

def test (covered : Prop) (sameHouse : Prop) (search : Prop) := search ↔ ¬covered ∧ sameHouse

theorem whatASearchImplies (covered : Prop) (sameHouse : Prop) (search : Prop) : test covered sameHouse search → search → ¬covered ∧ sameHouse := by
  unfold test at *
  grind

theorem whenCoveringMatters (covered : Prop) (sameHouse : Prop) (search : Prop) : test covered sameHouse search → ∀ b : Prop, test (¬covered) sameHouse b → (¬(search ↔ b) ↔ sameHouse) := by
  unfold test at *
  grind

end Talmud.MissingLeaven
