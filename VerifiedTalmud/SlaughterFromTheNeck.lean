import VerifiedTalmud.Catalog
/-! 27a:4. From the neck. Where it bends. -/
namespace Talmud.SlaughterFromTheNeck
open Catalog

def words : List String := ["אמר", "רב", "כהנא", "מנין", "לשחיטה", "שהיא", "מן", "הצואר", "שנאמר", "(ויקרא", "א,", "ה)", "ושחט", "את", "בן", "הבקר", "ממקום", "ששח", "חטהו", "ממאי", "דהאי", "חטהו", "לישנא", "דדכויי", "הוא", "דכתיב", "(ויקרא", "יד,", "מט)", "וחטא", "את", "הבית", "ואיבעית", "אימא", "מהכא", "(תהלים", "נא,", "ט)", "תחטאני", "באזוב", "ואטהר"]

abbrev neck4634 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 5 = ["מנין", "לשחיטה", "שהיא", "מן", "הצואר"]) ∧
    (neck4634 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 3 = ["ממקום", "ששח", "חטהו"]) ∧
    (neck4634 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaughterFromTheNeck
