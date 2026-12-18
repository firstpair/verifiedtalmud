import VerifiedTalmud.Catalog
/-! 21b:16–17. The field is sold to pay a wife’s marriage contract or a creditor. The flag says whether the buyer prefers paying in a lump. Some buyers prefer a wife, who accepts payment little by little. -/
namespace Talmud.ForTheWifeOrTheCreditor
open Catalog

def paragraph16 : List String := ["אומר", "שדה", "פלוני", "בסימניה", "ובמצריה", "כך", "היא", "יפה", "וכך", "היא", "שומא", "כל", "הרוצה", "ליקח", "יבא", "ויקח", "על", "מנת", "ליתן", "לאשה", "בכתובתה", "ולבעל", "חוב", "בחובו"]
def paragraph17 : List String := ["למה", "לי", "למימר", "על", "מנת", "ליתן", "לאשה", "כתובתה", "ולבעל", "חוב", "חובו", "דאיכא", "דניחא", "ליה", "בבעל", "חוב", "דמיקל", "בזוזי", "ואיכא", "דניחא", "ליה", "באשה", "דשקלה", "על", "יד", "על", "יד"]

def words : List String := paragraph16 ++ paragraph17
abbrev attracts2416 (prefersBulk : Bool) : String := if prefersBulk then "creditor" else "wife"

theorem textualCase  :
    ((words.drop 16).take 8 = ["על", "מנת", "ליתן", "לאשה", "בכתובתה", "ולבעל", "חוב", "בחובו"]) ∧
    (attracts2416 true = "creditor") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 42).take 9 = ["ואיכא", "דניחא", "ליה", "באשה", "דשקלה", "על", "יד", "על", "יד"]) ∧
    (attracts2416 false = "wife") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForTheWifeOrTheCreditor
