import VerifiedTalmud.Catalog

namespace Talmud.SleepingAttribution
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 8:3:8.
MODELING: True flags denote permission in the sleeping case. Use the initial uncertainty before testing the suggested alignment. The pairing names Joshua ben Levi without assigning him either opinion outright. -/

def split (p : Person) (hanina : Prop) (levi : Prop) := p=«rabbi-yehoshua-b-levi» ∧ ¬(hanina ↔ levi)

def align (hanina : Prop) (elazar : Prop) := hanina ↔ elazar

theorem proposedIdentification (hanina : Prop) (levi : Prop) (elazar : Prop) : split «rabbi-yehoshua-b-levi» hanina levi → align hanina elazar → elazar → ¬levi := by
  unfold split align at *
  grind

theorem whatUncertaintyLeaves  : ∀ b : Prop, ∃ h : Prop, split «rabbi-yehoshua-b-levi» h b := by
  intro b; exact ⟨¬b, by unfold split; grind⟩

end Talmud.SleepingAttribution
