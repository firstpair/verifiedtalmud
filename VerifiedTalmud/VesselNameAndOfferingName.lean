import VerifiedTalmud.Catalog
/-! 3b:10–13. Separate the object of the intention from whether the mismatch is visible. Test relevance of the intention to invalidation. Under Ashi’s account hold the object fixed and vary the visibility of the mismatch. -/
namespace Talmud.VesselNameAndOfferingName
open Catalog

def paragraph10 : List String := ["רב", "אשי", "אמר", "ל\"ק", "כאן", "בקומץ", "(מנחת)", "מחבת", "לשום", "מרחשת", "כאן", "בקומץ", "מנחת", "מחבת", "לשום", "מנחת", "מרחשת"]
def paragraph11 : List String := ["(מנחת)", "מחבת", "לשום", "מרחשת", "במנא", "קא", "מחשב", "ומחשבה", "במנא", "לא", "פסלה", "מנחת", "מחבת", "לשום", "מנחת", "מרחשת", "במנחה", "דפסלה", "בה", "מחשבה", "קא", "מחשב"]
def paragraph12 : List String := ["והא", "תנא", "מפני", "שמעשיה", "מוכיחין", "עליה", "קאמר", "הכי", "קאמר", "אע\"ג", "דמחשבה", "מינכר", "היא", "תיפסל"]
def paragraph13 : List String := ["ומאי", "אבל", "בזבחים", "אינו", "כן", "אע\"ג", "דשחיטה", "אחת", "לכולן", "זריקה", "אחת", "לכולן", "קבלה", "אחת", "לכולן", "בזביחה", "דפסלה", "ביה", "מחשבה", "קא", "מחשב"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev relevant (offeringNamed _obvious : Bool) := offeringNamed

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 4 = ["רב", "אשי", "אמר", "ל\"ק"] ∧
     (words.drop 21).take 7 = ["במנא", "קא", "מחשב", "ומחשבה", "במנא", "לא", "פסלה"] ∧
     (words.drop 33).take 6 = ["במנחה", "דפסלה", "בה", "מחשבה", "קא", "מחשב"]) ∧
    (relevant false v = false ∧ relevant true v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 48).take 5 = ["אע\"ג", "דמחשבה", "מינכר", "היא", "תיפסל"] ∧
     (words.drop 68).take 6 = ["בזביחה", "דפסלה", "ביה", "מחשבה", "קא", "מחשב"]) ∧
    (relevant o true = relevant o false ∧ relevant true false ≠ relevant false false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.VesselNameAndOfferingName
