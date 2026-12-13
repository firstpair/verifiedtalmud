import VerifiedTalmud.Catalog

namespace Talmud.DoubleMention
open Catalog
set_option autoImplicit false

def explanation (p : Person) (m c : Prop) := p=«rav-huna» ∧ (m ∨ c)

theorem openCase (c : Prop) : explanation «rav-huna» True c ∧ explanation «rav-huna» False c ↔ c := by
  unfold explanation at *
  grind

theorem isolate (m c : Prop) (a : explanation «rav-huna» m c) (b : ¬c) : m ∧ ¬explanation «rav-huna» False c := by
  unfold explanation at *
  grind

end Talmud.DoubleMention
