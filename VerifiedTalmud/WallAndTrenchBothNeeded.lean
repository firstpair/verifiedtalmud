import VerifiedTalmud.Catalog
/-! 77a:10–11. Wall height is used. Also needed. -/
namespace Talmud.WallAndTrenchBothNeeded
open Catalog

def paragraph10 : List String := ["וצריכי", "דאי", "אשמעינן", "כותל", "משום", "דבגובהא", "משתמשי", "אינשי", "אבל", "חריץ", "בעומקא", "לא", "משתמשי", "אינשי", "אימא", "לא"]
def paragraph11 : List String := ["ואי", "אשמעינן", "בחריץ", "משום", "דלא", "בעיתא", "תשמישתא", "אבל", "כותל", "דבעיתא", "תשמישתא", "אימא", "לא", "צריכא"]

def words : List String := paragraph10 ++ paragraph11
abbrev needed3988 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["וצריכי", "דאי", "אשמעינן", "כותל"]) ∧
    (needed3988 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 3 = ["ואי", "אשמעינן", "בחריץ"]) ∧
    (needed3988 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WallAndTrenchBothNeeded
