import VerifiedTalmud.Catalog

namespace Talmud.PresentForTheSage
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 3:7:2.
MODELING: Distinguish Jeremiah's ordinary qualified kin from the extension for a sage, narrowed in the account to those present. Model eligibility during the festival, not later honors. -/

def ordinary (p : Person) (kin : Prop) (mourns : Prop) := p=«rabbi-yirmeyah» ∧ kin ∧ mourns

def extension (kin : Prop) (mourns : Prop) (sage : Prop) (present : Prop) := (kin ∧ mourns) ∨ (sage ∧ present)

theorem extraParticipants (kin : Prop) (mourns : Prop) (sage : Prop) (present : Prop) : extension kin mourns sage present ∧ ¬ordinary «rabbi-yirmeyah» kin mourns ↔ sage ∧ present ∧ (¬kin ∨ ¬mourns) := by
  unfold ordinary extension at *
  grind

theorem absenceAsDefense (kin : Prop) (mourns : Prop) (sage : Prop) (present : Prop) : sage → (¬extension kin mourns sage present ↔ ¬present ∧ ¬ordinary «rabbi-yirmeyah» kin mourns) := by
  unfold ordinary extension at *
  grind

end Talmud.PresentForTheSage
