import VerifiedTalmud.Catalog

namespace Talmud.PreparatoryActs
open Catalog
set_option autoImplicit false

def ruling (p : Person) (a b c : Prop) := p=«rav» ∧ (a → ¬b) ∧ (a → ¬c)

theorem possible (a : Prop) : ruling «rav» a True False ∧ ruling «rav» a False True ↔ ¬a := by
  unfold ruling at *
  grind

theorem needed (a b c : Prop) (x : a) : ruling «rav» a b c ↔ ¬b ∧ ¬c := by
  unfold ruling at *
  grind

end Talmud.PreparatoryActs
