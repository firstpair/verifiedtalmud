import VerifiedTalmud.Catalog
/-! 114b:4–5. The first flag marks a time when private altars are forbidden and the second a private altar. The plain Rabbi Shimon of the baraita is taken to be Rabbi Shimon ben Yoḥai. “Within one of your gates” limits it to the time when all Israel enter through one gate, so while private altars are permitted there is no violation. -/
namespace Talmud.PaschalOfferingOnAPrivateAltar
open Catalog

def paragraph4 : List String := ["רבה", "אמר", "טעמיה", "דרבי", "שמעון", "כדתניא", "רבי", "שמעון", "אומר", "מנין", "לזובח", "פסח", "בבמת", "יחיד", "בשעת", "איסור", "הבמות", "שהוא", "בלא", "תעשה", "ת\"ל", "(דברים", "טז,", "ה)", "לא", "תוכל", "לזבוח", "את", "הפסח"]
def paragraph5 : List String := ["יכול", "אף", "בשעת", "היתר", "הבמות", "כן", "ת\"ל", "באחד", "שעריך", "לא", "אמרתי", "לך", "אלא", "בשעה", "שכל", "ישראל", "נכנסין", "בשער", "אחד"]

def words : List String := paragraph4 ++ paragraph5
abbrev violates (altarsForbidden privateAltar : Bool) := altarsForbidden && privateAltar

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 1 = ["רבה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 6).take 3 = ["רבי", "שמעון", "אומר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 24).take 5 = ["לא", "תוכל", "לזבוח", "את", "הפסח"]) ∧
    (violates true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 42).take 6 = ["בשעה", "שכל", "ישראל", "נכנסין", "בשער", "אחד"]) ∧
    (violates false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PaschalOfferingOnAPrivateAltar
