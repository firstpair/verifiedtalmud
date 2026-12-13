import VerifiedTalmud.Catalog

namespace Talmud.SearchAlternatives
open Catalog
set_option autoImplicit false

def search (p : Person) (a b c : Prop) := p=«rav-chisda» ∧ a ∧ b ∧ c ∨ p=«rav-yosef-b-chiyya» ∧ (a ∨ b ∨ c)

theorem gap (a b c : Prop) : search «rav-yosef-b-chiyya» a b c ∧ ¬search «rav-chisda» a b c ↔ (a ∨ b ∨ c) ∧ (¬a ∨ ¬b ∨ ¬c) := by
  have distinct : «rav-chisda» ≠ «rav-yosef-b-chiyya» := by decide
  unfold search at *
  grind

theorem repair (a b : Prop) : search «rav-chisda» a b True ∧ search «rav-yosef-b-chiyya» a b True ↔ a ∧ b := by
  have distinct : «rav-chisda» ≠ «rav-yosef-b-chiyya» := by decide
  unfold search at *
  grind

end Talmud.SearchAlternatives
