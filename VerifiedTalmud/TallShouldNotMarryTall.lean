import VerifiedTalmud.Catalog
/-! 45b:7–8. He teaches that kipeaḥ means a tall person, disqualified for priestly service; Rabbi Abbahu objects that God takes pride in tall people. The flags mark a tall husband and a tall wife. A tall man should not marry a tall woman lest a beanpole issue from them. ר"ל is Reish Lakish. -/
namespace Talmud.TallShouldNotMarryTall
open Catalog

def paragraph7 : List String := ["קפח:", "תני", "רב", "זביד", "גבוה", "איני", "והתני", "ר'", "אבהו", "מנין", "שהקב\"ה", "משתבח", "בבעלי", "קומה", "שנאמר", "(עמוס", "ב,", "ט)", "ואנכי", "השמדתי", "את", "האמורי", "מפניהם", "אשר", "כגובה", "ארזים", "גבהו", "אמר", "רב", "פפא", "באריכא", "שמיטה", "סניא"]
def paragraph8 : List String := ["אמר", "ר\"ל", "גבוה", "לא", "ישא", "גבוהית", "שמא", "יצא", "מהן", "תורן", "ננס", "לא", "ישא", "ננסת", "שמא", "יצא", "מהם", "אצבעי", "לבן", "לא", "ישא", "לבנה", "שמא", "יצא", "מהם", "בוהק", "שחור", "לא", "ישא", "שחורה", "שמא", "יצא", "מהן", "טפוח:"]

def words : List String := paragraph7 ++ paragraph8
abbrev blemishedPriest (tall : Bool) (reading : String) : Bool := tall && reading = "kipeaḥ"
abbrev advisedMatch (tallHusband tallWife : Bool) := !(tallHusband && tallWife)

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 1).take 3 = ["תני", "רב", "זביד"]) else
  if p = «rabbi-abahu» then decide ((words.drop 6).take 3 = ["והתני", "ר'", "אבהו"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 33).take 3 = ["אמר", "ר\"ל", "גבוה"]) else
  false

theorem textualCase  :
    (inPassage «rav-zevid» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 5 = ["קפח:", "תני", "רב", "זביד", "גבוה"]) ∧
    (blemishedPriest true "kipeaḥ" = true ∧ blemishedPriest false "kipeaḥ" = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 35).take 4 = ["גבוה", "לא", "ישא", "גבוהית"]) ∧
    (advisedMatch true w = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TallShouldNotMarryTall
