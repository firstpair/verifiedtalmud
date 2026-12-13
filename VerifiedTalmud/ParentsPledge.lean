import VerifiedTalmud.Catalog

namespace Talmud.ParentsPledge
open Catalog
set_option autoImplicit false

def reason (p : Person) (g m a : Prop) := p=«rava» ∧ (¬g ∧ a ∧ (m → ¬g))

theorem counter (g m a : Prop) (x : reason «rava» g m a) : ¬(a → g) ∧ a := by
  unfold reason at *
  grind

theorem both (g m : Prop) (x : ¬g) : reason «rava» g m True ∧ reason «rava» g (¬m) True := by
  unfold reason at *
  grind

end Talmud.ParentsPledge
