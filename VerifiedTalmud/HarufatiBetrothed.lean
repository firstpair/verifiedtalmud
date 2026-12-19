import VerifiedTalmud.Catalog
/-! 6a:5–7. Betrothed. Judean usage. -/
namespace Talmud.HarufatiBetrothed
open Catalog

def paragraph5 : List String := ["איבעיא", "להו", "חרופתי", "מהו", "ת\"ש", "דתניא", "האומר", "חרופתי", "מקודשת", "שכן", "ביהודה", "קורין", "לארוסה", "חרופה", "ויהודה", "הויא", "רובא", "דעלמא"]
def paragraph6 : List String := ["ה\"ק", "האומר", "חרופתי", "מקודשת", "שנאמר", "(ויקרא", "יט,", "כ)", "והיא", "שפחה", "נחרפת", "לאיש", "ועוד", "ביהודה", "קורין", "לארוסה", "חרופה", "ויהודה", "ועוד", "לקרא", "אלא", "ה\"ק", "האומר", "חרופה", "ביהודה", "מקודשת", "שכן", "ביהודה", "קורין", "לארוסה", "חרופה"]
def paragraph7 : List String := ["במאי", "עסקינן", "אילימא", "בשאין", "מדבר", "עמה", "על", "עסקי", "גיטה", "וקידושיה", "מנא", "ידעה", "מאי", "קאמר", "לה", "ואלא", "במדבר", "עמה", "על", "עסקי", "גיטה", "וקידושיה", "אע\"ג", "דלא", "אמר", "לה", "נמי"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev betrothed5028 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 3 = ["האומר", "חרופתי", "מקודשת"]) ∧
    (betrothed5028 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["שכן", "ביהודה", "קורין", "לארוסה", "חרופה"]) ∧
    (betrothed5028 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HarufatiBetrothed
