import VerifiedTalmud.Catalog

namespace Talmud.PartialAgreement
open Catalog
set_option autoImplicit false

def comparison (p : Person) (j m a : Prop) := p=«rabbi-meir» ∧ ((j → a) ∧ (m → ¬a))

theorem attribution (j m a : Prop) (x : comparison «rabbi-meir» j m a) (q : m) : ¬j ∧ ¬a := by
  unfold comparison at *
  grind

theorem limit (j m : Prop) : (comparison «rabbi-meir» j m True ∨ comparison «rabbi-meir» j m False) ↔ ¬(j ∧ m) := by
  unfold comparison at *
  grind

end Talmud.PartialAgreement
