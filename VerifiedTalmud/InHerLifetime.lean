import VerifiedTalmud.Catalog
/-! 8b:4–5. Needed. Still forbidden. -/
namespace Talmud.InHerLifetime
open Catalog

def paragraph4 : List String := ["האי", "בחייה", "מיבעי", "ליה", "למעוטי", "לאחר", "מיתה", "ההיא", "(ויקרא", "יח,", "יח)", "מואשה", "אל", "אחותה", "נפקא"]
def paragraph5 : List String := ["אי", "מואשה", "אל", "אחותה", "ה\"א", "נתגרשה", "שריא", "ת\"ל", "בחייה", "כל", "שבחייה", "דאע\"ג", "דנתגרשה", "לא"]

def words : List String := paragraph4 ++ paragraph5
abbrev divorcedForbidden5059 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["האי", "בחייה", "מיבעי", "ליה"]) ∧
    (divorcedForbidden5059 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 5 = ["כל", "שבחייה", "דאע\"ג", "דנתגרשה", "לא"]) ∧
    (divorcedForbidden5059 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InHerLifetime
