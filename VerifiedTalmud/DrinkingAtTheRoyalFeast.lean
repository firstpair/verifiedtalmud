import VerifiedTalmud.Catalog
/-! 4b:11–13. Test the objection about ordinary wine before its prohibition. For now, assume neither proposed argument for eating. Treat royal custom and the reading of the slaughter narrative as independently available premises. -/
namespace Talmud.DrinkingAtTheRoyalFeast
open Catalog

def paragraph11 : List String := ["ודלמא", "משתא", "אשתי", "מיכל", "לא", "אכל", "מאי", "שנא", "שתיה", "דאמרינן", "מומר", "לעבודת", "כוכבים", "לא", "הוי", "מומר", "לכל", "התורה", "כולה", "אכילה", "נמי", "מומר", "לעבודת", "כוכבים", "לא", "הוי", "מומר", "לכל", "התורה", "כולה"]
def paragraph12 : List String := ["הכי", "השתא", "שתיה", "סתם", "יינן", "הוא", "ועדיין", "לא", "נאסר", "יינן", "של", "עובדי", "כוכבים", "אבל", "אכילה", "אימא", "לך", "מומר", "לעבודת", "כוכבים", "הוי", "מומר", "לכל", "התורה", "כולה"]
def paragraph13 : List String := ["איבעית", "אימא", "לאו", "אורחיה", "דמלכא", "משתיא", "בלא", "מיכלא", "ואיבעית", "אימא", "ויזבח", "ויסיתהו", "כתיב", "במה", "הסיתו", "בזביחה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev consistent (wineBan royalCustom slaughterEvidence drank ate : Bool) := (drank = true → wineBan = false) ∧ (royalCustom = true → drank = true → ate = true) ∧ (slaughterEvidence = true → ate = true)

theorem textualCase (b : Bool) :
    ((words.drop 0).take 6 = ["ודלמא", "משתא", "אשתי", "מיכל", "לא", "אכל"] ∧
     (words.drop 36).take 7 = ["ועדיין", "לא", "נאסר", "יינן", "של", "עובדי", "כוכבים"]) ∧
    (consistent b false false true false ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (c s : Bool) :
    ((words.drop 57).take 6 = ["לאו", "אורחיה", "דמלכא", "משתיא", "בלא", "מיכלא"] ∧
     (words.drop 68).take 3 = ["במה", "הסיתו", "בזביחה"]) ∧
    (¬ consistent false c s true false ↔ c = true ∨ s = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

end Talmud.DrinkingAtTheRoyalFeast
