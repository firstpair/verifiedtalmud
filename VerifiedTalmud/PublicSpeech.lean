import VerifiedTalmud.Catalog

namespace Talmud.PublicSpeech
open Catalog
set_option autoImplicit false

def covers (p : Person) (s h q : Prop) := p=«rav-nahman-b-yitzhak» ∧ (s ∨ (h ∧ q))

theorem added (s h q : Prop) : (covers «rav-nahman-b-yitzhak» s h q ∧ ¬s) ↔ ¬s ∧ h ∧ q := by
  unfold covers at *
  grind

theorem silence (s h : Prop) : (covers «rav-nahman-b-yitzhak» s h True ∧ ¬covers «rav-nahman-b-yitzhak» s h False) ↔ h ∧ ¬s := by
  unfold covers at *
  grind

end Talmud.PublicSpeech
