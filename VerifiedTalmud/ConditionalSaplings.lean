import VerifiedTalmud.Catalog

namespace Talmud.ConditionalSaplings
open Catalog
set_option autoImplicit false

def conditional (n s : Prop) := (n ∧ s)

theorem parallel (n a b : Prop) : (conditional n a ∧ ¬ conditional n b) ↔ n ∧ a ∧ ¬b := by
  unfold conditional at *
  grind

theorem untilFormula (a b : Prop) : (¬ conditional False a ∧ ¬ conditional False b) ∧ ((conditional True a ↔ conditional True b) ↔ (a ↔ b)) := by
  unfold conditional at *
  grind

end Talmud.ConditionalSaplings
