import VerifiedTalmud.Catalog

namespace Talmud.EnclosureParity
open Catalog
set_option autoImplicit false

def valid (p : Person) (g b : Nat) := p=«rav-pappa» ∧ g≤b ∨ p=«rav-huna-b-r-yehoshua» ∧ g<b

theorem equal (g b : Nat) : valid «rav-pappa» g b ∧ ¬valid «rav-huna-b-r-yehoshua» g b ↔ g=b := by
  have distinct : «rav-pappa» ≠ «rav-huna-b-r-yehoshua» := by decide
  unfold valid at *
  grind

theorem repair (g b k : Nat) (x : ¬valid «rav-pappa» g b) : valid «rav-huna-b-r-yehoshua» g (b+k) ↔ k>g-b := by
  have distinct : «rav-pappa» ≠ «rav-huna-b-r-yehoshua» := by decide
  unfold valid at *
  grind

end Talmud.EnclosureParity
