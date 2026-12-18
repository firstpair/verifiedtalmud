import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 37a:2–5. Distinguish exemption for orphans from the need for an interest in land. Compare a perforated pot suspended above ground with a pot resting on a usable site. Leave all other qualifications fixed. -/
namespace Talmud.ProzbolGround
open Catalog

def needed (teacher : Person) (orphan : Prop) := teacher = «shmuel-(amora)» ∧ ¬ orphan
def site (speaker : Person) (stand hole : Prop) := speaker = «rav-yehudah-b-yechezkel» ∧ (stand ∨ hole)

def attribution2 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "יתומין", "אין", "צריכין", "פרוסבול", "וכן", "תני", "רמי", "בר", "חמא", "יתומין", "אין", "צריכין", "פרוסבול", "דר\"ג", "ובית", "דינו", "אביהן", "של", "יתומין"]
def attribution3 : List String := ["תנן", "התם", "אין", "כותבין", "פרוסבול", "אלא", "על", "הקרקע", "אם", "אין", "לו", "מזכהו", "בתוך", "שדהו", "כל", "שהו", "וכמה", "כל", "שהו", "אמר", "רב", "חייא", "בר", "אשי", "אמר", "רב", "אפילו", "קלח", "של", "כרוב", "אמר", "רב", "יהודה", "אפי'", "השאילו", "מקום", "לתנור", "ולכירים", "כותבין", "עליו", "פרוסבול"]
def attribution4 : List String := ["איני", "והתני", "הלל", "אין", "כותבין", "פרוסבול", "אלא", "על", "עציץ", "נקוב", "בלבד", "נקוב", "אין", "שאינו", "נקוב", "לא"]

def participant (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((attribution2.drop 11).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rav-chiya-b-ashi» then decide ((attribution3.drop 20).take 4 = ["רב", "חייא", "בר", "אשי"]) else
  if p = «rav» then decide ((attribution3.drop 24).take 3 = ["אמר", "רב", "אפילו"]) else
  if p = «hillel» then decide ((attribution4.drop 1).take 2 = ["והתני", "הלל"]) else
  false

theorem holeMatters (s : Prop) :
    (participant «rav-chiya-b-ashi» = true ∧
     participant «rav» = true ∧
     participant «hillel» = true) ∧
    (site «rav-yehudah-b-yechezkel» s True ∧ ¬ site «rav-yehudah-b-yechezkel» s False ↔ ¬ s) := by
  refine ⟨by decide, ?_⟩
  simp [site]

theorem blocked (o s h : Prop) :
    (participant «rami-b-hama» = true ∧
     participant «rav-chiya-b-ashi» = true ∧
     participant «rav» = true ∧
     participant «hillel» = true) ∧
    (needed «shmuel-(amora)» o ∧ ¬ site «rav-yehudah-b-yechezkel» s h ↔ ¬o ∧ ¬s ∧ ¬h) := by
  refine ⟨by decide, ?_⟩
  simp [site,needed]

theorem exempt (s h : Prop) : (participant «rami-b-hama» = true ∧
     participant «rav-chiya-b-ashi» = true ∧
     participant «rav» = true) ∧
    (¬ (needed «shmuel-(amora)» True ∧ ¬ site «rav-yehudah-b-yechezkel» s h)) := by
  refine ⟨by decide, ?_⟩
  simp [needed]

end Talmud.ProzbolGround
