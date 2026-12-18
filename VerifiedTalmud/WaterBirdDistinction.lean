import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WaterBirdDistinction
open Catalog

/- SOURCE: Chullin 56a:11–12.
MODELING: Test the unqualified additional classification against the reply restricting it to water birds. Hold other grounds absent. Condition is the disputed case with the separate disqualifier absent. -/

def universal (condition : Prop) (barred : Prop) := condition → barred

def limited (waterBird : Prop) (condition : Prop) (barred : Prop) := condition ∧ waterBird → barred

def attribution11 : List String := ["אמר", "ליה", "רב", "נחמן", "לרב", "ענן", "מר", "אמר", "שמואל", "בדיק", "בידא", "ומכשר", "והונא", "חברין", "אמר", "רב", "בדיק", "בידא", "ומכשר", "והתני", "לוי", "טרפות", "שמנו", "חכמים", "בבהמה", "כנגדן", "בעוף", "יתר", "עליהן", "עוף", "נשבר", "העצם", "אע\"פ", "שלא", "ניקב", "קרום", "של", "מוח", "אמר", "ליה", "ההוא", "בעוף", "של", "מים", "הואיל", "ואין", "לו", "קרום", "אין", "לו", "קרום", "ס\"ד", "אלא", "הואיל", "וקרומו", "רך"]
def attribution12 : List String := ["ההיא", "תרנגולתא", "דהואי", "בי", "רב", "חנא", "שדרה", "לקמיה", "דרב", "מתנא", "נשבר", "העצם", "ולא", "ניקב", "קרום", "של", "מוח", "הואי", "ואכשרה", "א\"ל", "והתני", "לוי", "טרפות", "שמנו", "חכמים", "בבהמה", "כנגדן", "בעוף", "יתר", "עליהן", "עוף", "נשבר", "העצם", "אע\"פ", "שלא", "ניקב", "קרום", "של", "מוח", "אמר", "ליה", "התם", "בעוף", "של", "מים", "הואיל", "ואין", "לו", "קרום", "אין", "לו", "קרום", "ס\"ד", "אלא", "אימא", "הואיל", "וקרומו", "רך"]

def participant (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((attribution11.drop 2).take 2 = ["רב", "נחמן"]) else
  if p = «rav-anan» then decide ((attribution11.drop 4).take 2 = ["לרב", "ענן"]) else
  if p = «shmuel-(amora)» then decide ((attribution11.drop 8).take 1 = ["שמואל"]) else
  if p = «rav-huna» then decide ((attribution11.drop 12).take 2 = ["והונא", "חברין"]) else
  if p = «rav» then decide ((attribution11.drop 14).take 3 = ["אמר", "רב", "בדיק"]) else
  if p = «levi-b-sisi» then decide ((attribution11.drop 20).take 1 = ["לוי"]) else
  if p = «rav-chana» then decide ((attribution12.drop 4).take 2 = ["רב", "חנא"]) else
  if p = «rav-matenah» then decide ((attribution12.drop 8).take 2 = ["דרב", "מתנא"]) else
  false

theorem scopeOfCounterexample (waterBird : Prop) (condition : Prop) (barred : Prop) : (participant «rav-nachman-b-yaakov» = true ∧
     participant «rav-anan» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav-huna» = true ∧
     participant «rav» = true ∧
     participant «levi-b-sisi» = true ∧
     participant «rav-chana» = true ∧
     participant «rav-matenah» = true) ∧
    (¬universal condition barred → (limited waterBird condition barred ↔ ¬waterBird)) := by
  refine ⟨by decide, ?_⟩
  unfold universal limited at *
  grind

theorem waterCase (waterBird : Prop) (condition : Prop) (barred : Prop) : (participant «rav-nachman-b-yaakov» = true ∧
     participant «rav-anan» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav-huna» = true ∧
     participant «rav» = true ∧
     participant «levi-b-sisi» = true ∧
     participant «rav-chana» = true ∧
     participant «rav-matenah» = true) ∧
    (waterBird → (universal condition barred ↔ limited waterBird condition barred)) := by
  refine ⟨by decide, ?_⟩
  unfold universal limited at *
  grind

end Talmud.WaterBirdDistinction
