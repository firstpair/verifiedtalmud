import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SilenceAndAwareness
open Catalog

/- SOURCE: Shabbat 148b:2.
MODELING: Model the rationale for withholding ineffective protest assuming it would only supply knowledge, leaving conduct unchanged. No inference of permission from silence. -/

def inadvertent (conduct : Prop) (known : Prop) (permitted : Prop) := conduct ∧ ¬known ∧ ¬permitted

def deliberate (conduct : Prop) (known : Prop) (protest : Prop) (permitted : Prop) := conduct ∧ (known ∨ protest) ∧ ¬permitted

def attribution2 : List String := ["וא\"ל", "רבא", "בר", "רב", "חנן", "לאביי", "תנן", "לא", "מספקין", "ולא", "מטפחין", "ולא", "מרקדין", "ביו\"ט", "וקא", "חזינן", "דעבדין", "ולא", "אמרינן", "להו", "ולא", "מידי", "ולטעמיך", "הא", "דאמר", "רבא", "לא", "ליתיב", "איניש", "אפומא", "דלחייא", "דילמא", "מיגנדר", "ליה", "חפץ", "ואתי", "לאיתויי", "והא", "קא", "חזינן", "נמי", "דמותבי", "חצבי", "ויתבן", "אפומא", "דמבואה", "ולא", "אמרינן", "להו", "ולא", "מידי", "אלא", "הנח", "לישראל", "מוטב", "שיהו", "שוגגין", "ואל", "יהו", "מזידין"]

def participant (p : Person) : Bool :=
  if p = «rabbah-b-rav-chanan» then decide ((attribution2.drop 1).take 4 = ["רבא", "בר", "רב", "חנן"]) else
  if p = «abaye» then decide ((attribution2.drop 5).take 1 = ["לאביי"]) else
  if p = «rava» then decide ((attribution2.drop 24).take 2 = ["דאמר", "רבא"]) else
  false

theorem effectOfWarning (conduct : Prop) (known : Prop) (protest : Prop) (permitted : Prop) : (participant «rabbah-b-rav-chanan» = true ∧
     participant «abaye» = true ∧
     participant «rava» = true) ∧
    (inadvertent conduct known permitted → (deliberate conduct known protest permitted ↔ protest)) := by
  refine ⟨by decide, ?_⟩
  unfold inadvertent deliberate at *
  grind

theorem silenceCannotCertifyPermission (conduct : Prop) (known : Prop) (protest : Prop) (permitted : Prop) : (participant «rabbah-b-rav-chanan» = true ∧
     participant «abaye» = true ∧
     participant «rava» = true) ∧
    (conduct → ¬known → ¬protest → ¬permitted → inadvertent conduct known permitted ∧ ¬deliberate conduct known protest permitted) := by
  refine ⟨by decide, ?_⟩
  unfold inadvertent deliberate at *
  grind

end Talmud.SilenceAndAwareness
