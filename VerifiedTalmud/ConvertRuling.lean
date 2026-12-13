import VerifiedTalmud.Catalog

namespace Talmud.ConvertRuling
open Catalog
set_option autoImplicit false

def challenge (p : Person) (a o : Prop) := p=«rav-nahman-b-yitzhak» ∧ (o ∧ ¬a)

theorem conflict (a o : Prop) (h : challenge «rav-nahman-b-yitzhak» a o) : ¬(o → a) ∧ ¬(o ↔ a) := by
  unfold challenge at *
  grind

theorem premise (a o b : Prop) (x : challenge «rav-nahman-b-yitzhak» a o) (y : o ∧ b → a) : ¬b ∧ ¬(o → b) := by
  unfold challenge at *
  grind

end Talmud.ConvertRuling
