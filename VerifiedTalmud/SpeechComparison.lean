import VerifiedTalmud.Catalog

namespace Talmud.SpeechComparison
open Catalog
set_option autoImplicit false

def basis (p : Person) (v c : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (v ∨ c)

theorem distinguish (v c : Prop) : basis «rav-yehudah-b-yechezkel» v c ∧ ¬v ↔ c ∧ ¬v := by
  unfold basis at *
  grind

theorem failure (v c : Prop) : ¬basis «rav-yehudah-b-yechezkel» v c ↔ ¬v ∧ ¬c := by
  unfold basis at *
  grind

end Talmud.SpeechComparison
