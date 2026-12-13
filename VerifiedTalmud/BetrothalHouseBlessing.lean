import VerifiedTalmud.Catalog

namespace Talmud.BetrothalHouseBlessing
open Catalog

/- SOURCE: Ketubot 7b:7–8.
MODELING: Restrict the extra betrothal location to Judea as in Abaye's account. Wedding denotes the ordinary location. -/

def ordinary (wedding : Prop) := wedding

def extended (p : Person) (wedding : Prop) (judea : Prop) := p=abaye ∧ (wedding ∨ judea)

theorem distinctApplication (wedding : Prop) (judea : Prop) : extended abaye wedding judea ∧ ¬ordinary wedding ↔ judea ∧ ¬wedding := by
  unfold ordinary extended at *
  grind

theorem regionSensitivity (wedding : Prop) (judea : Prop) : ¬(extended abaye wedding judea ↔ extended abaye wedding (¬judea)) ↔ ¬wedding := by
  unfold extended at *
  grind

end Talmud.BetrothalHouseBlessing
