import VerifiedTalmud.Catalog

namespace Talmud.RepeatedUnit
open Catalog

/- SOURCE: Berakhot 33b:27–29.
MODELING: Zeira’s analogy restricted by the resolution to verse repetition. Treat each scenario as a single mode. -/

def comparison (p : Person) (verse : Prop) (silenced : Prop) := p=«rav-zera» ∧ (verse → silenced)

def objection (words : Prop) (silenced : Prop) := words → ¬silenced

theorem compatibleReading (words : Prop) (verse : Prop) (silenced : Prop) : comparison «rav-zera» verse silenced → objection words silenced → words ∨ verse → (silenced ↔ verse) := by
  unfold comparison objection at *
  grind

theorem collapseImpossible (words : Prop) (verse : Prop) (silenced : Prop) : comparison «rav-zera» verse silenced → objection words silenced → (words ↔ verse) → ¬words ∧ ¬verse := by
  unfold comparison objection at *
  grind

end Talmud.RepeatedUnit
