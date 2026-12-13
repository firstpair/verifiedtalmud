import VerifiedTalmud.Catalog

namespace Talmud.WageInference
open Catalog
set_option autoImplicit false

def order (p : Person) (j r : Prop) := p=«rav-shesha-b-rav-idi» ∧ (j → r)

theorem extension (j r : Prop) (h : order «rav-shesha-b-rav-idi» j r) (k : j) : r ∧ ¬(¬j ∧ ¬r) := by
  unfold order at *
  grind

theorem reversal (j r : Prop) : (¬ order «rav-shesha-b-rav-idi» j r ∧ order «rav-shesha-b-rav-idi» r j) ↔ j ∧ ¬r := by
  unfold order at *
  grind

end Talmud.WageInference
