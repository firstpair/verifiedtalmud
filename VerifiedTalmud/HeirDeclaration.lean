import VerifiedTalmud.Catalog

namespace Talmud.HeirDeclaration
open Catalog
set_option autoImplicit false

def oath (p : Person) (c d w r : Prop) := p=«rabbi-elazar-b-pedat» ∧ ((r ↔ ¬c ∧ ¬d ∧ ¬w))

theorem written (c d w r : Prop) (x : oath «rabbi-elazar-b-pedat» c d w r) (h : ¬c ∧ ¬d) : (r ↔ ¬w) ∧ ¬oath «rabbi-elazar-b-pedat» c d (¬w) r := by
  unfold oath at *
  grind

theorem silence (c d : Prop) : (oath «rabbi-elazar-b-pedat» c d False True ∧ oath «rabbi-elazar-b-pedat» c d True False) ↔ ¬(c ∨ d) := by
  unfold oath at *
  grind

end Talmud.HeirDeclaration
