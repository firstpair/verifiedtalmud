import VerifiedTalmud.Catalog

namespace Talmud.ConcealedCalendarExplanation
open Catalog

/- SOURCE: Shabbat 129a:19–20.
MODELING: Compare Shmuel's stated explanation with the Gemara's alternative for the observed behavior. Neither is treated as medical advice. Test when the observation could identify one explanation. -/

def stated (p : Person) (procedure : Prop) (observed : Prop) := p=«shmuel-(amora)» ∧ observed ∧ procedure

def concealed (solstice : Prop) (observed : Prop) := observed ∧ solstice

theorem ambiguousEvidence (procedure : Prop) (solstice : Prop) (observed : Prop) : stated «shmuel-(amora)» procedure observed ∧ concealed solstice observed ↔ observed ∧ procedure ∧ solstice := by
  unfold stated concealed at *
  grind

theorem narratorCorrection (procedure : Prop) (solstice : Prop) (observed : Prop) : concealed solstice observed ∧ ¬stated «shmuel-(amora)» procedure observed ↔ observed ∧ solstice ∧ ¬procedure := by
  unfold stated concealed at *
  grind

end Talmud.ConcealedCalendarExplanation
