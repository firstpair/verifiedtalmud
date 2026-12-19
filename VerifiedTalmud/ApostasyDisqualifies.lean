import VerifiedTalmud.Catalog
/-! 96a:17–18. Not in it. The flag says whether teruma. -/
namespace Talmud.ApostasyDisqualifies
open Catalog

def paragraph17 : List String := ["אלא", "מעתה", "(שמות", "יב,", "מג)", "(וכל)", "בן", "נכר", "לא", "יאכל", "בו", "ה\"נ", "דבו", "אינו", "אוכל", "אבל", "אוכל", "הוא", "פסח", "לדורות", "אמר", "קרא", "ועבדת"]
def paragraph18 : List String := ["אלא", "בו", "למה", "לי", "בו", "המרת", "דת", "פוסלת", "ואין", "המרת", "דת", "פוסלת", "בתרומה"]

def words : List String := paragraph17 ++ paragraph18
abbrev disqualifies4294 (teruma : Bool) : Bool := !teruma

theorem textualCase  :
    ((words.drop 6).take 5 = ["בן", "נכר", "לא", "יאכל", "בו"]) ∧
    (disqualifies4294 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 9 = ["בו", "המרת", "דת", "פוסלת", "ואין", "המרת", "דת", "פוסלת", "בתרומה"]) ∧
    (disqualifies4294 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ApostasyDisqualifies
