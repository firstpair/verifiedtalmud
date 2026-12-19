import VerifiedTalmud.Catalog
/-! 11a:10. For the ongoing flow in this passage neither Reish Lakish nor Rabbi Yoḥanan uses a further sighting to establish a new fixed pattern. Model that purpose of examination alone. The qualification at 11a:12 restricts Rabbi Yoḥanan’s position to a flow that had ceased. Hold the period under discussion fixed. -/
namespace Talmud.ExaminationDuringAnOpenFlow
open Catalog

def words : List String := ["גמ׳", "חוץ", "מן", "הנדה", "דבתוך", "ימי", "נדתה", "לא", "בעי", "בדיקה"]

def context11ap11 : List String := ["הניחא", "לרבי", "שמעון", "בן", "לקיש", "דאמר", "אשה", "קובעת", "לה", "וסת", "בתוך", "ימי", "זיבתה", "ואין", "אשה", "קובעת", "לה", "וסת", "בתוך", "ימי", "נדתה", "שפיר", "אלא", "לרבי", "יוחנן", "דאמר", "אשה", "קובעת", "לה", "וסת", "בתוך", "ימי", "נדתה", "תבדוק", "דילמא", "קבעה", "לה", "וסת"]
def context11ap12 : List String := ["אמר", "לך", "רבי", "יוחנן", "כי", "אמינא", "אנא", "היכא", "דחזיתיה", "ממעין", "סתום", "אבל", "חזיתיה", "ממעין", "פתוח", "לא", "אמרי"]
def canEstablish (yohanan flowHadStopped : Bool) := yohanan && flowHadStopped
def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((context11ap11.drop 1).take 4 = ["לרבי", "שמעון", "בן", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context11ap12.drop 2).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (opinion : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 3 = ["חוץ", "מן", "הנדה"]) ∧
    (((context11ap12.drop 9).take 8 = ["ממעין", "סתום", "אבל", "חזיתיה", "ממעין", "פתוח", "לא", "אמרי"]) ∧ (canEstablish opinion false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases opinion <;> decide

theorem consequence (stopped : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 6 = ["דבתוך", "ימי", "נדתה", "לא", "בעי", "בדיקה"]) ∧
    (((context11ap12.drop 9).take 8 = ["ממעין", "סתום", "אבל", "חזיתיה", "ממעין", "פתוח", "לא", "אמרי"]) ∧ (canEstablish true stopped ≠ canEstablish false stopped ↔ stopped = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases stopped <;> decide

end Talmud.ExaminationDuringAnOpenFlow
