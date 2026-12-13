import VerifiedTalmud.Catalog

namespace Talmud.EmptyDwelling
open Catalog
set_option autoImplicit false

def restricts (p : Person) (g : Prop) := p=«rabbi-meir» ∨ p=«rabbi-yose-b-chalafta» ∧ g

theorem diagnose (p : Person) : restricts p True ∧ ¬restricts p False ↔ p=«rabbi-yose-b-chalafta» := by
  have distinct : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold restricts at *
  grind

theorem agreement (g : Prop) : (restricts «rabbi-meir» g ↔ restricts «rabbi-yose-b-chalafta» g) ↔ g := by
  have distinct : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold restricts at *
  grind

end Talmud.EmptyDwelling
