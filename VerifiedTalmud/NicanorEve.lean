import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.NicanorEve
open Catalog

/- SOURCE: Taanit 18b:5–6.
MODELING: Compare restoration of a fasting prohibition on the twelfth as the eve of Nicanor with Rav Ashi's refusal to restore it after abolition. Hold other grounds absent. -/

def ordinary (eve : Prop) (barred : Prop) := eve → barred

def reply (p : Person) (abolished : Prop) (barred : Prop) := p=«rav-ashi» ∧ (abolished → ¬barred)

def attribution5 : List String := ["לא", "בני", "ארבעה", "עשר", "וקא", "קרו", "ליה", "בתריסר", "ודקאמרת", "יום", "טריינוס", "הוא", "יום", "טריינוס", "גופיה", "בטולי", "בטלוהו", "הואיל", "ונהרגו", "בו", "שמעיה", "ואחיה", "אחיו", "כי", "הא", "דרב", "נחמן", "גזר", "תעניתא", "בתריסר", "אמרו", "ליה", "רבנן", "יום", "טוריינוס", "הוא", "אמר", "להו", "יום", "טוריינוס", "גופיה", "בטולי", "בטלוהו", "הואיל", "ונהרגו", "בו", "שמעיה", "ואחיה", "אחיו"]
def attribution6 : List String := ["ותיפוק", "ליה", "דהוה", "ליה", "יום", "שלפני", "ניקנור", "אמר", "רב", "אשי", "השתא", "איהו", "גופיה", "בטלוהו", "משום", "יום", "ניקנור", "ניקום", "ונגזר"]

def participant (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((attribution5.drop 25).take 2 = ["דרב", "נחמן"]) else
  if p = «trajanus» then decide ((attribution5.drop 8).take 3 = ["ודקאמרת", "יום", "טריינוס"]) else
  if p = «shemaiah-of-taanit» then decide ((attribution5.drop 19).take 5 = ["בו", "שמעיה", "ואחיה", "אחיו", "כי"]) else
  if p = «ahijah-brother-of-shemaiah» then decide ((attribution5.drop 21).take 3 = ["ואחיה", "אחיו", "כי"]) else
  if p = «nicanor-greek-general» then decide ((attribution6.drop 5).take 2 = ["שלפני", "ניקנור"]) else
  false

theorem competingStatuses (abolished : Prop) (eve : Prop) (barred : Prop) : (participant «rav-nachman-b-yaakov» = true ∧
     participant «trajanus» = true ∧
     participant «shemaiah-of-taanit» = true ∧
     participant «ahijah-brother-of-shemaiah» = true ∧
     participant «nicanor-greek-general» = true) ∧
    (abolished → eve → (reply «rav-ashi» abolished barred ↔ ¬ordinary eve barred)) := by
  refine ⟨by decide, ?_⟩
  unfold ordinary reply at *
  grind

theorem scopeOfAbolition (abolished : Prop) (eve : Prop) (barred : Prop) : (participant «rav-nachman-b-yaakov» = true ∧
     participant «trajanus» = true ∧
     participant «shemaiah-of-taanit» = true ∧
     participant «ahijah-brother-of-shemaiah» = true ∧
     participant «nicanor-greek-general» = true) ∧
    (reply «rav-ashi» abolished barred → abolished → eve → ¬barred ∧ ¬ordinary eve barred) := by
  refine ⟨by decide, ?_⟩
  unfold ordinary reply at *
  grind

end Talmud.NicanorEve
