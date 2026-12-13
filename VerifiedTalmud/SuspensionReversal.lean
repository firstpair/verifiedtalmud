import VerifiedTalmud.Catalog

namespace Talmud.SuspensionReversal
open Catalog

/- SOURCE: Menachot 30b:4–5.
MODELING: Rav rules for suspension. Compare transmitting this by wording with naming the first authority when the assignments can be reversed. Choice means the received instruction is suspension. -/

def explicitRule (p : Person) (choice : Prop) := p=rav ∧ choice

def byName (firstSuspends : Prop) (swapped : Prop) (choice : Prop) := choice ↔ ¬(firstSuspends ↔ swapped)

theorem attributionFragility (firstSuspends : Prop) (swapped : Prop) (choice : Prop) : explicitRule rav choice → (byName firstSuspends swapped choice ↔ ¬(firstSuspends ↔ swapped)) := by
  unfold explicitRule byName at *
  grind

theorem noInvariantName (firstSuspends : Prop) (choice : Prop) : ¬(byName firstSuspends False choice ∧ byName firstSuspends True choice) := by
  unfold byName at *
  grind

end Talmud.SuspensionReversal
