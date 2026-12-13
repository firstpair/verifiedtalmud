import VerifiedTalmud.Catalog

namespace Talmud.PatriarchProofs
open Catalog
set_option autoImplicit false

def ground (p : Person) (s c : Prop) := (p=«abraham» ∧ s) ∨ (p=«isaac» ∧ c)

theorem both (s c : Prop) : (ground «abraham» s c ∧ ground «isaac» s c) ↔ s ∧ c := by
  have distinct : «abraham» ≠ «isaac» := by decide
  unfold ground at *
  grind

theorem loss (s c : Prop) : (ground «abraham» s c ∧ ¬ ground «isaac» s c) ↔ s ∧ ¬c := by
  have distinct : «abraham» ≠ «isaac» := by decide
  unfold ground at *
  grind

end Talmud.PatriarchProofs
