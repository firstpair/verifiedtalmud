import VerifiedTalmud.Catalog
/-! 100b:3–5. Honor of dead. Seven. -/
namespace Talmud.GravePathNoMeasure
open Catalog

def paragraph3 : List String := ["דרך", "הקבר", "אין", "לה", "שיעור:", "משום", "יקרא", "דשכבא:"]
def paragraph4 : List String := ["המעמד", "דייני", "ציפורי", "אמרו", "בת", "ד'", "קבין", "כו':", "ת\"ר", "המוכר", "קברו", "דרך", "קברו", "מקום", "מעמדו", "ובית", "הספדו", "באין", "בני", "משפחה", "וקוברין", "אותו", "על", "כרחו", "משום", "פגם", "משפחה:"]
def paragraph5 : List String := ["ת\"ר", "אין", "פוחתין", "משבעה", "מעמדות", "ומושבות", "למת", "כנגד", "(קהלת", "א,", "ב)", "הבל", "הבלים", "אמר", "קהלת", "הבל", "הבלים", "הכל", "הבל"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev stations5023 : Nat := 7

theorem textualCase  :
    ((words.drop 5).take 3 = ["משום", "יקרא", "דשכבא:"]) ∧
    (stations5023 = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 36).take 6 = ["אין", "פוחתין", "משבעה", "מעמדות", "ומושבות", "למת"]) ∧
    (stations5023 = 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GravePathNoMeasure
