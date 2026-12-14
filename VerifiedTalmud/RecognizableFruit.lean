import VerifiedTalmud.Catalog

namespace Talmud.RecognizableFruit
open Catalog
set_option autoImplicit false

def reason (p : Person) (r d a : Prop) := p=«rav-pappa» ∧ ((a ↔ r ∧ ¬d))

theorem different (r a b : Prop) (x : reason «rav-pappa» r False a) (y : reason «rav-pappa» r True b) : (¬(a ↔ b) ↔ r) ∧ ¬b := by
  unfold reason at *
  grind

theorem failure (r d : Prop) (x : reason «rav-pappa» r d False) : (¬d → ¬r) ∧ reason «rav-pappa» True True False := by
  unfold reason at *
  grind

end Talmud.RecognizableFruit
