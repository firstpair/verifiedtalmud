import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ConcealedCalendarExplanation
open Catalog

/- SOURCE: Shabbat 129a:19–20.
MODELING: Compare Shmuel's stated explanation with the Gemara's alternative for the observed behavior. Neither is treated as medical advice. Test when the observation could identify one explanation. -/

def stated (p : Person) (procedure : Prop) (observed : Prop) := p=«shmuel-(amora)» ∧ observed ∧ procedure

def concealed (solstice : Prop) (observed : Prop) := observed ∧ solstice

def attribution19 : List String := ["אבלט", "אשכחיה", "לשמואל", "דגני", "בשמשא", "א\"ל", "חכימא", "דיהודאי", "בישא", "מי", "הוי", "טבא", "א\"ל", "יומא", "דהקזה", "הוא"]

def participant (p : Person) : Bool :=
  if p = «ablet» then decide ((attribution19.drop 0).take 1 = ["אבלט"]) else
  false

theorem ambiguousEvidence (procedure : Prop) (solstice : Prop) (observed : Prop) : (participant «ablet» = true) ∧
    (stated «shmuel-(amora)» procedure observed ∧ concealed solstice observed ↔ observed ∧ procedure ∧ solstice) := by
  refine ⟨by decide, ?_⟩
  unfold stated concealed at *
  grind

theorem narratorCorrection (procedure : Prop) (solstice : Prop) (observed : Prop) : (participant «ablet» = true) ∧
    (concealed solstice observed ∧ ¬stated «shmuel-(amora)» procedure observed ↔ observed ∧ solstice ∧ ¬procedure) := by
  refine ⟨by decide, ?_⟩
  unfold stated concealed at *
  grind

end Talmud.ConcealedCalendarExplanation
