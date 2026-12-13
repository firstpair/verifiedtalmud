import VerifiedTalmud.Catalog

namespace Talmud.SeparatedMilk
open Catalog

/- SOURCE: Ketubot 60a:7–8.
MODELING: Sheshet’s permission as applied by the answer to separated milk. Compare with the direct case within the older age group discussed. -/

def first (p : Person) (separate : Prop) (permitted : Prop) := p=«rav-sheshet» ∧ (separate → permitted)

def other (separate : Prop) (permitted : Prop) := ¬separate → ¬permitted

theorem reconciliation (separate : Prop) (permitted : Prop) : first «rav-sheshet» separate permitted ∧ other separate permitted ↔ (separate ↔ permitted) := by
  unfold first other at *
  grind

theorem overextension (separate : Prop) (permitted : Prop) : first «rav-sheshet» separate permitted → permitted → (¬other separate permitted ↔ ¬separate) := by
  unfold first other at *
  grind

end Talmud.SeparatedMilk
