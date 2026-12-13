import VerifiedTalmud.Catalog

namespace Talmud.AscentCondition
open Catalog
set_option autoImplicit false

def undo (p : Person) (v x : Prop) := p=«rava» ∧ ¬v ∧ x ∨ p=«rav-ashi» ∧ v ∧ x

theorem different (v x : Prop) : ¬(undo «rava» v x ↔ undo «rav-ashi» v x) ↔ x := by
  have distinct : «rava» ≠ «rav-ashi» := by decide
  unfold undo at *
  grind

theorem switch (v x : Prop) : undo «rava» v x ↔ undo «rav-ashi» (¬v) x := by
  have distinct : «rava» ≠ «rav-ashi» := by decide
  unfold undo at *
  grind

end Talmud.AscentCondition
