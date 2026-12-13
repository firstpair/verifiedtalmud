import VerifiedTalmud.Catalog

namespace Talmud.SubstituteTax
open Catalog
set_option autoImplicit false

def classify (p : Person) (r s : Prop) := p=«rav» ∧ r ∧ ¬s

theorem separate (r s : Prop) (h : r ∨ s) : ¬classify «rav» r s ↔ s := by
  unfold classify at *
  grind

theorem contrast (r : Prop) : classify «rav» r False ∧ ¬classify «rav» r True ↔ r := by
  unfold classify at *
  grind

end Talmud.SubstituteTax
