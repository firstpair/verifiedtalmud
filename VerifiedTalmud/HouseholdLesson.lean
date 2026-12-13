import VerifiedTalmud.Catalog

namespace Talmud.HouseholdLesson
open Catalog

/- SOURCE: Bava Metzia 75a:10.
MODELING: Consider only the instructional exception reported from Rav. Compare it with imposing the closing habituation objection as a veto wherever its risk is admitted. -/

def proposal (p : Person) (household : Prop) (lesson : Prop) := p=rav ∧ household ∧ lesson

def filtered (household : Prop) (lesson : Prop) (risk : Prop) := household ∧ lesson ∧ ¬risk

theorem vetoDomain (household : Prop) (lesson : Prop) (risk : Prop) : proposal rav household lesson ∧ ¬filtered household lesson risk ↔ household ∧ lesson ∧ risk := by
  unfold proposal filtered at *
  grind

theorem outsideScope (household : Prop) (lesson : Prop) (risk : Prop) : ¬risk → (¬filtered household lesson risk ↔ ¬proposal rav household lesson) ∧ (¬filtered household lesson risk → ¬household ∨ ¬lesson) := by
  unfold proposal filtered at *
  grind

end Talmud.HouseholdLesson
