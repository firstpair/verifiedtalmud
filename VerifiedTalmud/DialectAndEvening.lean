import VerifiedTalmud.Catalog

namespace Talmud.DialectAndEvening
open Catalog

/- SOURCE: Pesachim 3a:9.
MODELING: Use true for the local label noghei. Separate two communities' labels from the shared interpretation of or. -/

def huna (p : Person) (hunaLabel : Prop) (evening : Prop) := p=«rav-huna» ∧ hunaLabel ∧ evening

def judah (p : Person) (judahLabel : Prop) (evening : Prop) := p=«rav-yehudah-b-yechezkel» ∧ ¬judahLabel ∧ evening

theorem noLexicalUniformity (hunaLabel : Prop) (judahLabel : Prop) (evening : Prop) : huna «rav-huna» hunaLabel evening → judah «rav-yehudah-b-yechezkel» judahLabel evening → ¬(hunaLabel ↔ judahLabel) := by
  unfold huna judah at *
  grind

theorem recoveringMeaning (hunaLabel : Prop) (judahLabel : Prop) (evening : Prop) : hunaLabel → ¬judahLabel → (huna «rav-huna» hunaLabel evening ↔ judah «rav-yehudah-b-yechezkel» judahLabel evening) := by
  unfold huna judah at *
  grind

end Talmud.DialectAndEvening
