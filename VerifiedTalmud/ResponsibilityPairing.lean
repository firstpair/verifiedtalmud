import VerifiedTalmud.Catalog

namespace Talmud.ResponsibilityPairing
open Catalog
set_option autoImplicit false

def husband (p : Person) (b : Prop) := p=«rabbi-yehudah-b-ilai» ∨ p=«rabbi-yose-b-chalafta» ∨ p=«rabbi-meir» ∧ ¬b

theorem discriminator (b : Prop) : (husband «rabbi-meir» b ↔ husband «rabbi-yose-b-chalafta» b) ↔ ¬b := by
  have a : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  have c : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold husband at *
  grind

theorem stable (b : Prop) : (husband «rabbi-yehudah-b-ilai» b ∧ husband «rabbi-yose-b-chalafta» b) ∧ (husband «rabbi-meir» b ↔ ¬husband «rabbi-meir» (¬b)) := by
  have a : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  have c : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold husband at *
  grind

end Talmud.ResponsibilityPairing
