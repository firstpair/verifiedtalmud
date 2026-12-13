import VerifiedTalmud.Catalog

namespace Talmud.ExaminationReceipt
open Catalog
set_option autoImplicit false

def receipt (p : Person) (r t d : Prop) := p=«rabbi-yonah» ∧ (r ∨ t ∧ d)

theorem substitute (r t d : Prop) : (receipt «rabbi-yonah» r t d ∧ ¬r) ↔ ¬r ∧ t ∧ d := by
  unfold receipt at *
  grind

theorem test_matters (r d : Prop) : (receipt «rabbi-yonah» r True d ∧ ¬ receipt «rabbi-yonah» r False d) ↔ d ∧ ¬r := by
  unfold receipt at *
  grind

end Talmud.ExaminationReceipt
