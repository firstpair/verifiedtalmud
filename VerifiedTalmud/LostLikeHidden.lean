import VerifiedTalmud.Catalog
/-! 16b:7–9. Like hidden. Witnesses burned. -/
namespace Talmud.LostLikeHidden
open Catalog

def paragraph7 : List String := ["א\"ה", "היינו", "נשרפה", "ועוד", "הטמינה", "מאי", "איכא", "למימר", "ותו", "איבדה", "למה", "לי", "אלא", "כל", "איבדה", "כי", "הטמינה", "בפנינו", "דמי", "ולא", "יהבינן", "לה", "עד", "דאמרי", "עדים", "נשרפה", "כתובתה"]
def paragraph8 : List String := ["מאן", "דמתני", "לה", "אברייתא", "כל", "שכן", "אמתני'", "ומאן", "דמתני", "לה", "אמתני'", "אבל", "אברייתא", "לא", "כי", "קושיא:"]
def paragraph9 : List String := ["אם", "יש", "עדים", "כו':", "וליחוש", "דלמא", "מפקא", "עדי", "הינומא", "בהאי", "ב\"ד", "וגביא", "והדר", "מפקא", "עדי", "הינומא", "בבי", "דינא", "אחרינא", "וגביא", "במקום", "דלא", "אפשר", "ודאי", "כתבינן", "שובר:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev paid5554 : Bool := false

theorem textualCase  :
    ((words.drop 12).take 7 = ["אלא", "כל", "איבדה", "כי", "הטמינה", "בפנינו", "דמי"]) ∧
    (paid5554 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 5 = ["עד", "דאמרי", "עדים", "נשרפה", "כתובתה"]) ∧
    (paid5554 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LostLikeHidden
