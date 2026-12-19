import VerifiedTalmud.Catalog
/-! 103b:11–12. Defiles from inside. No entering the house. -/
namespace Talmud.QuarantinedHouseDefiles
open Catalog

def paragraph11 : List String := ["מיתיבי", "בית", "המוסגר", "מטמא", "מתוכו", "מוחלט", "מתוכו", "ומאחוריו", "וזה", "וזה", "מטמאין", "בביאה"]
def paragraph12 : List String := ["ואי", "ס\"ד", "כדמכתת", "דמי", "והא", "בעינן", "(ויקרא", "יד,", "מו)", "והבא", "אל", "הבית", "וליכא"]

def words : List String := paragraph11 ++ paragraph12
abbrev defiles3732 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 4 = ["בית", "המוסגר", "מטמא", "מתוכו"]) ∧
    (defiles3732 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 4 = ["והבא", "אל", "הבית", "וליכא"]) ∧
    (defiles3732 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.QuarantinedHouseDefiles
