import VerifiedTalmud.Catalog
/-! 37b:15–16. The first flag marks being told in the street, the second the torn fringe; he would have cast off the garment. The first flag marks human dignity, the second a Torah prohibition, which the dictum says it overrides. -/
namespace Talmud.TornFringeOnTheFestivalSabbath
open Catalog

def paragraph15 : List String := ["רבינא", "הוה", "קא", "אזיל", "אבתריה", "דמר", "בר", "רב", "אשי", "בשבתא", "דריגלא", "איפסיק", "קרנא", "דחוטיה", "ולא", "אמר", "ליה", "ולא", "מידי", "כד", "מטא", "לביתיה", "אמר", "ליה", "מהתם", "איפסיק", "א\"ל", "אי", "אמרת", "לי", "מהתם", "שדיתיה"]
def paragraph16 : List String := ["והא", "אמר", "מר", "גדול", "כבוד", "הבריות", "שדוחה", "את", "לא", "תעשה", "שבתורה"]

def words : List String := paragraph15 ++ paragraph16
abbrev wouldDiscard (toldInStreet fringeTorn : Bool) := toldInStreet && fringeTorn
abbrev dignityOverrides (humanDignity torahProhibition : Bool) := humanDignity && torahProhibition

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 3 = ["רבינא", "הוה", "קא"]) else
  if p = «mar-b-rav-ashi» then decide ((words.drop 5).take 4 = ["דמר", "בר", "רב", "אשי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 27).take 5 = ["אי", "אמרת", "לי", "מהתם", "שדיתיה"]) ∧
    (wouldDiscard true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (p : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 35).take 8 = ["גדול", "כבוד", "הבריות", "שדוחה", "את", "לא", "תעשה", "שבתורה"]) ∧
    (dignityOverrides true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TornFringeOnTheFestivalSabbath
