import VerifiedTalmud.Catalog

namespace Talmud.StudyAndLeisure
open Catalog
set_option autoImplicit false

def challenge (p : Person) (l n a : Prop) := p=«abaye» ∧ ((l → a) ∧ (n → ¬a))

theorem test (l n a : Prop) (x : challenge «abaye» l n a) : ¬(l ∧ n) ∧ (n → ¬l) := by
  unfold challenge at *
  grind

theorem limit : challenge «abaye» False False True ∧ challenge «abaye» True False True := by
  unfold challenge at *
  grind

end Talmud.StudyAndLeisure
