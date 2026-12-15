import VerifiedTalmud.Catalog
/-! 29a:14–16. Compare a ruined synagogue with a cemetery and distinguish feeding from leaving the grass in place. The remedy presupposes collection. Respect for the dead is attached to the opening restrictions. -/
namespace Talmud.GrassAtTwoSites
open Catalog

def paragraph14 : List String := ["עלו", "בו", "עשבים", "לא", "יתלוש", "מפני", "עגמת", "נפש:", "והתניא", "אינו", "תולש", "ומאכיל", "אבל", "תולש", "ומניח", "כי", "תנן", "נמי", "מתני'", "תולש", "ומאכיל", "תנן"]
def paragraph15 : List String := ["ת\"ר", "בית", "הקברות", "אין", "נוהגין", "בהן", "קלות", "ראש", "אין", "מרעין", "בהן", "בהמה", "ואין", "מוליכין", "בהן", "אמת", "המים", "ואין", "מלקטין", "בהן", "עשבים", "ואם", "ליקט", "שורפן", "במקומן", "מפני", "כבוד", "מתים"]
def paragraph16 : List String := ["אהייא", "אילימא", "אסיפא", "כיון", "ששורפן", "במקומן", "מאי", "כבוד", "מתים", "איכא", "אלא", "ארישא:"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev allowed (cemetery feeding : Bool) := !cemetery && !feeding
abbrev burnInPlace (cemetery collected : Bool) := cemetery && collected

theorem textualCase (f : Bool) :
    ((words.drop 9).take 6 = ["אינו", "תולש", "ומאכיל", "אבל", "תולש", "ומניח"] ∧
     (words.drop 39).take 4 = ["ואין", "מלקטין", "בהן", "עשבים"]) ∧
    (allowed false f ≠ allowed true f ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (c g f : Bool) :
    ((words.drop 43).take 4 = ["ואם", "ליקט", "שורפן", "במקומן"] ∧
     (words.drop 60).take 2 = ["אלא", "ארישא:"]) ∧
    (burnInPlace c g = true → allowed c f = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases g <;> cases f <;> decide

end Talmud.GrassAtTwoSites
