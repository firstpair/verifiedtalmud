import VerifiedTalmud.Catalog

namespace Talmud.AllegianceCriterion
open Catalog
set_option autoImplicit false

def account (p : Person) (w a : Prop) := w ∧ (p=«abaye» ∨ (p=«rava» ∧ a))

theorem conflict (w a : Prop) : account «abaye» w a ∧ ¬account «rava» w a ↔ w ∧ ¬a := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold account at *
  grind

theorem common (w a : Prop) : (account «abaye» w a ↔ account «rava» w a) ↔ (w → a) := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold account at *
  grind

end Talmud.AllegianceCriterion
