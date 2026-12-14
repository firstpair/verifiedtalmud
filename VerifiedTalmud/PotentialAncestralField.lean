import VerifiedTalmud.Catalog

namespace Talmud.PotentialAncestralField
open Catalog
set_option autoImplicit false

def contrast (p : Person) (a b c : Prop) := p=«rav-nahman-b-yitzhak» ∧ ((a → b) ∧ (c ↔ b))

theorem wider (a b c : Prop) (x : contrast «rav-nahman-b-yitzhak» a b c) : (¬(c ↔ a) ↔ b ∧ ¬a) ∧ (a → c) := by
  unfold contrast at *
  grind

theorem transfer (a : Prop) : contrast «rav-nahman-b-yitzhak» a True True ∧ (contrast «rav-nahman-b-yitzhak» a False False ↔ ¬a) := by
  unfold contrast at *
  grind

end Talmud.PotentialAncestralField
