import VerifiedTalmud.Catalog

namespace Talmud.AssemblyLender
open Catalog
set_option autoImplicit false

def forum (p : Person) (l a : Prop) := p=«amemar» ∧ ((l → a) ∧ (¬l → ¬a))

theorem split (a b : Prop) (h : forum «amemar» True a) (k : forum «amemar» False b) : (a ∨ b) ∧ ¬(a ∧ b) := by
  unfold forum at *
  grind

theorem identify (l m a b : Prop) (h : forum «amemar» l a) (k : forum «amemar» m b) : (a ↔ b) ↔ (l ↔ m) := by
  unfold forum at *
  grind

end Talmud.AssemblyLender
