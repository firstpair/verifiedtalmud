import VerifiedTalmud.Catalog

namespace Talmud.VoiceAndDecision
open Catalog
set_option autoImplicit false

def openCase (p : Person) (v b a : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (¬(v ∧ b) ∧ ¬a)

theorem residual (v a : Prop) (h : ¬a) : (openCase «rabbi-yehoshua-b-hananyah» v False a ∧ ¬openCase «rabbi-yehoshua-b-hananyah» v True a) ↔ v := by
  unfold openCase at *
  grind

theorem chronology (b a : Prop) (x : openCase «rabbi-yehoshua-b-hananyah» True b a) : openCase «rabbi-yehoshua-b-hananyah» False b a ∧ ¬b ∧ ¬a := by
  unfold openCase at *
  grind

end Talmud.VoiceAndDecision
