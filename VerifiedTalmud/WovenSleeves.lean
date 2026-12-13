import VerifiedTalmud.Catalog

namespace Talmud.WovenSleeves
open Catalog
set_option autoImplicit false

def construction (p : Person) (b s a j : Prop) := p=«abaye» ∧ (b ∧ s ∧ a ∧ ¬j)

theorem needle (b s a j : Prop) (x : construction «abaye» b s a j) : (a ∨ j) ∧ ¬(a → j) ∧ ¬ construction «abaye» b s j a := by
  unfold construction at *
  grind

theorem weakRule (b s a j : Prop) : ((b ∧ s ∧ (a ∨ j)) ∧ ¬ construction «abaye» b s a j) ↔ b ∧ s ∧ j := by
  unfold construction at *
  grind

end Talmud.WovenSleeves
