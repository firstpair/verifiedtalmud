import VerifiedTalmud.Catalog

namespace Talmud.SukkaRelief
open Catalog
set_option autoImplicit false

def permission (p : Person) (f o : Prop) := (p=«rav» ∧ f ∧ ¬o) ∨ (p=«rava» ∧ ¬f ∧ o)

theorem distinction (f o : Prop) (h : permission «rav» f o ∨ permission «rava» f o) : (o ↔ ¬f) ∧ (o ↔ permission «rava» f o) := by
  have distinct : «rav» ≠ «rava» := by decide
  unfold permission at *
  grind

theorem transfer (f o : Prop) (x : permission «rav» f o) : ¬permission «rava» f o ∧ ¬permission «rava» f (¬o) := by
  have distinct : «rav» ≠ «rava» := by decide
  unfold permission at *
  grind

end Talmud.SukkaRelief
