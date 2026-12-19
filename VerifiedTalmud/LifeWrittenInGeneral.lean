import VerifiedTalmud.Catalog
/-! 64b:1–2. Difficult. Living written. -/
namespace Talmud.LifeWrittenInGeneral
open Catalog

def paragraph1 : List String := ["אי", "הכי", "שפיר", "קשיא", "ליה"]
def paragraph2 : List String := ["משום", "דאית", "ליה", "פירכא", "לרבות", "כל", "דבר", "מהיכא", "קמייתי", "ליה", "מכלל", "בתרא", "כללא", "גופיה", "חיים", "כתיב", "ביה"]

def words : List String := paragraph1 ++ paragraph2
abbrev alive4787 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["אי", "הכי", "שפיר", "קשיא", "ליה"]) ∧
    (alive4787 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 5 = ["כללא", "גופיה", "חיים", "כתיב", "ביה"]) ∧
    (alive4787 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LifeWrittenInGeneral
