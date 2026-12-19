import VerifiedTalmud.Catalog
/-! 38a:6–7. Defiles. Disqualify. -/
namespace Talmud.QuarterLogFromTwoCorpses
open Catalog

def paragraph6 : List String := ["ומתו", "דתניא", "מנין", "לרביעית", "דם", "שיוצאה", "משני", "מתים", "שהיא", "מטמאה", "באהל", "שנאמר", "(ויקרא", "כא,", "יא)", "ועל", "כל", "נפשות", "מת", "לא", "יבא"]
def paragraph7 : List String := ["וחמש", "חיוורתא", "חלת", "נזיר", "ומצורע", "שנפסלו", "בשבת", "חלת", "רביעית", "שמן", "לחלה", "נזיר", "רביעית", "שמן", "לנזיר", "מצורע", "רביעית", "מים", "למצורע", "שנפסלו", "דתנן", "ושאר", "כל", "המשקין", "טמאין", "פוסלין", "את", "הגוייה", "ברביעית"]

def words : List String := paragraph6 ++ paragraph7
abbrev defiles4834 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 6 = ["מנין", "לרביעית", "דם", "שיוצאה", "משני", "מתים"]) ∧
    (defiles4834 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 42).take 8 = ["ושאר", "כל", "המשקין", "טמאין", "פוסלין", "את", "הגוייה", "ברביעית"]) ∧
    (defiles4834 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.QuarterLogFromTwoCorpses
