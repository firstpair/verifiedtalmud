import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 35a:1–4. Model the proposed parallel as agreement in purpose. Both common values satisfy that relation. Hold the bite fixed and treat rolling in the ashes as corroboration, without claiming it proves intention uniquely. -/
namespace Talmud.EvidenceOfTheOxUsingAshes
open Catalog

def paragraph1 : List String := ["אף", "הוא", "נמי", "דלא", "קבעי", "ליה", "וקתני", "פטור", "מפני", "שהוא", "נדון", "בנפשו"]
def paragraph2 : List String := ["לא", "שורו", "דומיא", "דידיה", "מה", "הוא", "דקבעי", "ליה", "אף", "שורו", "דקבעי", "ליה"]
def paragraph3 : List String := ["שורו", "היכי", "משכחת", "לה", "א\"ל", "רב", "אויא", "הכא", "במאי", "עסקינן", "בשור", "פקח", "שעלתה", "לו", "נשיכה", "בגבו", "וקא", "בעי", "למקלייה", "ואיגנדר", "בקוטמא"]
def paragraph4 : List String := ["ומנא", "ידעינן", "דלבתר", "דקלייה", "קמגנדר", "בקוטמא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev parallel (personNeeds oxNeeds : Bool) := personNeeds == oxNeeds
abbrev supports (bite rolls : Bool) := bite && rolls

def inPassage (p : Person) : Bool :=
  if p = «rav-avya» then decide ((words.drop 29).take 2 = ["רב", "אויא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-avya» = true ∧
     (words.drop 0).take 6 = ["אף", "הוא", "נמי", "דלא", "קבעי", "ליה"] ∧
     (words.drop 12).take 12 = ["לא", "שורו", "דומיא", "דידיה", "מה", "הוא", "דקבעי", "ליה", "אף", "שורו", "דקבעי", "ליה"]) ∧
    (parallel n n = true ∧ parallel n (!n) = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-avya» = true ∧
     (words.drop 28).take 12 = ["א\"ל", "רב", "אויא", "הכא", "במאי", "עסקינן", "בשור", "פקח", "שעלתה", "לו", "נשיכה", "בגבו"] ∧
     (words.drop 45).take 6 = ["ומנא", "ידעינן", "דלבתר", "דקלייה", "קמגנדר", "בקוטמא"]) ∧
    (supports true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.EvidenceOfTheOxUsingAshes
