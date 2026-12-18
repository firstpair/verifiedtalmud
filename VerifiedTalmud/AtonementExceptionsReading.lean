import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AtonementExceptionsReading
open Catalog

/- SOURCE: Keritot 7a:18–19.
MODELING: Use the three stated exception classes of Rabbi's own account as distinguished by Abaye. Covenant denotes repudiating the covenant. Hold all other circumstances fixed. -/

def qualifies (p : Person) (repudiates : Prop) (disrespects : Prop) (covenant : Prop) (repents : Prop) := p=rabi ∧ (repents ∨ ¬(repudiates ∨ disrespects ∨ covenant))

def requireAll (repents : Prop) := repents

def attribution18 : List String := ["אמר", "אביי", "לא", "קשיא", "הא", "רבי", "אליבא", "דרבי", "יהודה", "הא", "רבי", "אליבא", "דידיה", "דתניא", "רבי", "אומר", "כל", "עבירות", "שבתורה", "בין", "עשה", "תשובה", "ובין", "לא", "עשה", "תשובה", "יוה\"כ", "מכפר"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution18.drop 1).take 1 = ["אביי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution18.drop 7).take 2 = ["דרבי", "יהודה"]) else
  false

theorem widerAtonement (repudiates : Prop) (disrespects : Prop) (covenant : Prop) (repents : Prop) : (participant «abaye» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (qualifies rabi repudiates disrespects covenant repents ∧ ¬requireAll repents ↔ ¬repents ∧ ¬repudiates ∧ ¬disrespects ∧ ¬covenant) := by
  refine ⟨by decide, ?_⟩
  unfold qualifies requireAll at *
  grind

theorem singleObstacle (repudiates : Prop) (disrespects : Prop) (repents : Prop) : (participant «abaye» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (¬repudiates → ¬disrespects → (¬(qualifies rabi repudiates disrespects True repents ↔ qualifies rabi repudiates disrespects False repents) ↔ ¬repents)) := by
  refine ⟨by decide, ?_⟩
  unfold qualifies at *
  grind

end Talmud.AtonementExceptionsReading
