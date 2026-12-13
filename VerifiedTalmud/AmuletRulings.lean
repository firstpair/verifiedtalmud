import VerifiedTalmud.Catalog

namespace Talmud.AmuletRulings
open Catalog
set_option autoImplicit false

def reportedUse (p : Person) (l h s : Prop) := p=«rabbi-meir» ∧ (h ∧ (l ↔ s))

theorem opposite (l h s : Prop) : (reportedUse «rabbi-meir» l h s ∧ ¬ reportedUse «rabbi-meir» (¬l) h s) ↔ h ∧ ((l ∧ s) ∨ (¬l ∧ ¬s)) := by
  unfold reportedUse at *
  grind

theorem samePurpose (l h s : Prop) : (reportedUse «rabbi-meir» l h s ↔ reportedUse «rabbi-meir» (¬l) h (¬s)) ∧ ¬(reportedUse «rabbi-meir» l h s ∧ reportedUse «rabbi-meir» l h (¬s)) := by
  unfold reportedUse at *
  grind

end Talmud.AmuletRulings
