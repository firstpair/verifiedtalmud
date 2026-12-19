import VerifiedTalmud.Catalog
/-! 8a:16–17. From his flow. Count seven. -/
namespace Talmud.ZavTwoSightingsCountsSeven
open Catalog

def paragraph16 : List String := ["והשתא", "דאמרת", "מזובו", "לדרשא", "(ויקרא", "טו,", "יג)", "וכי", "יטהר", "הזב", "מזובו", "מאי", "דרשת", "ביה"]
def paragraph17 : List String := ["ההוא", "מיבעי", "ליה", "לכדתניא", "וכי", "יטהר", "הזב", "לכשיפסוק", "מזובו", "[מזובו]", "ולא", "מזובו", "ונגעו", "מזובו", "וספר", "לימד", "על", "זב", "בעל", "שתי", "ראיות", "שטעון", "ספירת", "שבעה"]

def words : List String := paragraph16 ++ paragraph17
abbrev days4394 : Nat := 7

theorem textualCase  :
    ((words.drop 0).take 4 = ["והשתא", "דאמרת", "מזובו", "לדרשא"]) ∧
    (days4394 = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 9 = ["לימד", "על", "זב", "בעל", "שתי", "ראיות", "שטעון", "ספירת", "שבעה"]) ∧
    (days4394 = 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZavTwoSightingsCountsSeven
