import VerifiedTalmud.Catalog
/-! 65a:1–2. Two names. Even two lines. -/
namespace Talmud.TwoWordsTwoNames
open Catalog

def paragraph1 : List String := ["בתרתי", "תיבות", "ש\"מ", "תרי", "שמות", "נינהו"]
def paragraph2 : List String := ["אלא", "מעתה", "(בראשית", "יד,", "ד)", "את", "כדר", "לעומר", "דפסק", "להו", "ספרא", "בתרי", "הכי", "נמי", "דתרתי", "שמי", "נינהו", "אמרי", "התם", "בשתי", "תיבות", "פסיק", "להו", "בשני", "שיטין", "לא", "פסיק", "להו", "אבל", "הכא", "אפי'", "בשני", "שיטין", "נמי", "פסיק", "להו:"]

def words : List String := paragraph1 ++ paragraph2
abbrev names4697 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 6 = ["בתרתי", "תיבות", "ש\"מ", "תרי", "שמות", "נינהו"]) ∧
    (names4697 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 8 = ["אבל", "הכא", "אפי'", "בשני", "שיטין", "נמי", "פסיק", "להו:"]) ∧
    (names4697 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoWordsTwoNames
