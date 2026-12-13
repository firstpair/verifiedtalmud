import VerifiedTalmud.Catalog

namespace Talmud.NameInheritance
open Catalog
set_option autoImplicit false

def reading (p : Person) (g i : Prop) := p=«rava» ∧ g → i

theorem pressure (g i : Prop) (a : reading «rava» g i) (x : ¬i) : ¬g ∧ ¬reading «rava» True i := by
  unfold reading at *
  grind

theorem converse (i : Prop) : reading «rava» True i ∧ reading «rava» False i ↔ i := by
  unfold reading at *
  grind

end Talmud.NameInheritance
