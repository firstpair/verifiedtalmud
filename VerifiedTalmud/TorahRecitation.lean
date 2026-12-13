import VerifiedTalmud.Catalog

namespace Talmud.TorahRecitation
open Catalog
set_option autoImplicit false

def silent (p : Person) (h a b : Prop) := p=«rabbi-meir» ∧ (¬h ∧ ¬a ∧ ¬b)

theorem before (h a b : Prop) (x : silent «rabbi-meir» h a b) : ¬(¬h → a) ∧ ¬(¬h → b) := by
  unfold silent at *
  grind

theorem mixed (h a : Prop) : ¬silent «rabbi-meir» h a (¬a) ∧ (¬silent «rabbi-meir» h False False ↔ h) := by
  unfold silent at *
  grind

end Talmud.TorahRecitation
