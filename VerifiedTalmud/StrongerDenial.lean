import VerifiedTalmud.Catalog

namespace Talmud.StrongerDenial
open Catalog
set_option autoImplicit false

def denial (p : Person) (d a : Prop) := p=«zeiri» ∧ d ∧ a ∨ p=«rav-assi» ∧ ¬d ∧ a

theorem gap (d a : Prop) (h : denial «zeiri» d a) : d ∧ a ∧ ¬denial «rav-assi» d a := by
  have distinct : «zeiri» ≠ «rav-assi» := by decide
  unfold denial at *
  grind

theorem evidence (d a : Prop) (x : denial «zeiri» d a ∨ denial «rav-assi» d a) : (denial «zeiri» d a ↔ d) ∧ (denial «rav-assi» d a ↔ ¬d) := by
  have distinct : «zeiri» ≠ «rav-assi» := by decide
  unfold denial at *
  grind

end Talmud.StrongerDenial
