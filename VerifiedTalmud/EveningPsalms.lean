import VerifiedTalmud.Catalog

namespace Talmud.EveningPsalms
open Catalog
set_option autoImplicit false

def silence (p : Person) (m e u : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (¬m ∧ (u → ¬e))

theorem restrict (m e u : Prop) (x : silence «rabbi-yehoshua-b-levi» m e u) (a : e) : ¬u ∧ ¬(e → m) := by
  unfold silence at *
  grind

theorem withoutPractice (m e : Prop) : (silence «rabbi-yehoshua-b-levi» m e True ∧ silence «rabbi-yehoshua-b-levi» m e False) ↔ ¬m ∧ ¬e := by
  unfold silence at *
  grind

end Talmud.EveningPsalms
