import VerifiedTalmud.Catalog

namespace Talmud.LifetimeClause
open Catalog
set_option autoImplicit false

def view (p : Person) (l a : Prop) := p=«rava» ∧ (l → a) ∨ p=«amemar» ∧ ¬a

theorem incompatible (l : Prop) : view «rava» l False ∧ view «amemar» l False ↔ ¬l := by
  have distinct : «rava» ≠ «amemar» := by decide
  unfold view at *
  grind

theorem identify (l a : Prop) (x : view «rava» l a) (y : view «amemar» l a) : ¬l ∧ ¬a := by
  have distinct : «rava» ≠ «amemar» := by decide
  unfold view at *
  grind

end Talmud.LifetimeClause
