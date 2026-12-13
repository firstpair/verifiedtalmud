import VerifiedTalmud.Catalog

namespace Talmud.PriorDisqualification
open Catalog
set_option autoImplicit false

def first (p : Person) (b d : Prop) := p=«rav-huna-b-r-yehoshua» ∧ b ∨ p=«rav-yosef-b-chiyya» ∧ d

theorem separate (b d : Prop) : (first «rav-yosef-b-chiyya» b d ∧ ¬first «rav-huna-b-r-yehoshua» b d) ↔ d ∧ ¬b := by
  have distinct : «rav-huna-b-r-yehoshua» ≠ «rav-yosef-b-chiyya» := by decide
  unfold first at *
  grind

theorem agreement (b d : Prop) : ((first «rav-yosef-b-chiyya» b d ↔ first «rav-huna-b-r-yehoshua» b d) ↔ (b ∧ d) ∨ (¬b ∧ ¬d)) := by
  have distinct : «rav-huna-b-r-yehoshua» ≠ «rav-yosef-b-chiyya» := by decide
  unfold first at *
  grind

end Talmud.PriorDisqualification
