import VerifiedTalmud.Catalog

namespace Talmud.EruvDirectionReversal
open Catalog
set_option autoImplicit false

def direction (p : Person) (e s k : Prop) := p=«rabbi-yitzhak» ∧ ((k ↔ (e ↔ s)))

theorem opposite (e s a b : Prop) (x : direction «rabbi-yitzhak» e s a) (y : direction «rabbi-yitzhak» e (¬s) b) : (a ↔ ¬b) ∧ ((a ↔ e) ↔ s) := by
  unfold direction at *
  grind

theorem cancel (e s a b : Prop) (x : direction «rabbi-yitzhak» e s a) (y : direction «rabbi-yitzhak» (¬e) (¬s) b) : (a ↔ b) ∧ ((b ↔ s) ↔ e) := by
  unfold direction at *
  grind

end Talmud.EruvDirectionReversal
