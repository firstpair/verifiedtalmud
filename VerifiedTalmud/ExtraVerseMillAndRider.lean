import VerifiedTalmud.Catalog
/-! 116a:1–2. Applied to millstones. Not extra. -/
namespace Talmud.ExtraVerseMillAndRider
open Catalog

def paragraph1 : List String := ["יתירא", "הוא", "כיון", "דיתירא", "הוא", "שדייה", "אריחים", "ורכב"]
def paragraph2 : List String := ["אבל", "הכא", "כי", "אם", "צלי", "אש", "לאו", "יתירא", "הוא", "דמבעי", "ליה", "לכדתניא", "בשעה", "שישנו", "בקום", "אכול", "צלי", "ישנו", "(שמות", "יב,", "ט)", "בבל", "תאכל", "נא", "בשעה", "שאינו", "בקום", "אכול", "צלי", "אינו", "בבל", "תאכל", "נא"]

def words : List String := paragraph1 ++ paragraph2
abbrev extra4043 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 8 = ["יתירא", "הוא", "כיון", "דיתירא", "הוא", "שדייה", "אריחים", "ורכב"]) ∧
    (extra4043 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 9 = ["אבל", "הכא", "כי", "אם", "צלי", "אש", "לאו", "יתירא", "הוא"]) ∧
    (extra4043 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExtraVerseMillAndRider
