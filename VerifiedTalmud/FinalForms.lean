import VerifiedTalmud.Catalog

namespace Talmud.FinalForms
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 1:9:13.
MODELING: Use one-based positions for a letter with two forms. Test only the stated orthographic rule. -/

def valid (position : Nat) (length : Nat) (finalForm : Prop) := 1≤position ∧ position≤length ∧ (finalForm ↔ position=length)

theorem extensionChange (position : Nat) (length : Nat) (finalForm : Prop) : valid position length finalForm → (¬valid position (length+1) finalForm ↔ finalForm) := by
  unfold valid at *
  grind

theorem distinctOccurrences (position : Nat) (length : Nat) (finalForm : Prop) : valid position length finalForm → ∀ i : Nat, valid i length True → i≠position → ¬finalForm := by
  unfold valid at *
  grind

end Talmud.FinalForms
