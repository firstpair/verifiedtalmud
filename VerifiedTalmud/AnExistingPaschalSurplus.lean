import VerifiedTalmud.Catalog
/-! 89a:6–8. The flag refers to the earlier animal. Its owner still needs a Paschal offering if the earlier animal was blemished. Model only the obstacle of initially designating a surplus animal. The suggested repair uses an existing surplus and leaves later objections open. -/
namespace Talmud.AnExistingPaschalSurplus
open Catalog

def paragraph6 : List String := ["וניתי", "מותר", "הפסח"]
def paragraph7 : List String := ["ונימא", "אי", "דידי", "בעל", "מום", "האי", "דאייתי", "השתא", "ניהוי", "פסח", "אי", "דידי", "תם", "הוא", "ניהוי", "האי", "דאייתי", "השתא", "שלמים", "דמותר", "הפסח", "נאכל", "ליום", "ולילה", "אחד"]
def paragraph8 : List String := ["וכי", "מפרישין", "תחלה", "למותרות", "ונטרחו", "ונייתי", "מותר", "הפסח"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
inductive Role1255 where
  | paschal | surplus
  deriving DecidableEq
open Role1255
abbrev choose1255 (blemished : Bool) := if blemished then paschal else surplus
abbrev available1255 (blemished alreadySurplus : Bool) := choose1255 blemished = paschal ∨ alreadySurplus = true

theorem textualCase (b : Bool) :
    ((words.drop 4).take 18 = ["אי", "דידי", "בעל", "מום", "האי", "דאייתי", "השתא", "ניהוי", "פסח", "אי", "דידי", "תם", "הוא", "ניהוי", "האי", "דאייתי", "השתא", "שלמים"]) ∧
    (choose1255 b = surplus ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s : Bool) :
    ((words.drop 28).take 8 = ["וכי", "מפרישין", "תחלה", "למותרות", "ונטרחו", "ונייתי", "מותר", "הפסח"]) ∧
    ((available1255 true s ∧ available1255 false s) ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AnExistingPaschalSurplus
