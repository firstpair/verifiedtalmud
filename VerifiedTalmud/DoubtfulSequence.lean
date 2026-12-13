import VerifiedTalmud.Catalog

namespace Talmud.DoubtfulSequence
open Catalog
set_option autoImplicit false

def pure (p : Person) (m h : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (¬m ∨ h)

theorem doubt (m h : Prop) (_x : ¬(m ∧ h)) : (pure «rabbi-yehoshua-b-hananyah» m h ∧ ¬h) ↔ ¬m ∧ ¬h := by
  unfold pure at *
  grind

theorem reversal (m h : Prop) (x : ¬(m ∧ h)) : (pure «rabbi-yehoshua-b-hananyah» m h ∧ pure «rabbi-yehoshua-b-hananyah» h m) ↔ ¬m ∧ ¬h := by
  unfold pure at *
  grind

end Talmud.DoubtfulSequence
