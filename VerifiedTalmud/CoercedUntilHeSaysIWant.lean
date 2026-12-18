import VerifiedTalmud.Catalog
/-! 50a:1–2. The flag says whether he says he wants it. Until he says “I want.” -/
namespace Talmud.CoercedUntilHeSaysIWant
open Catalog

def paragraph1 : List String := ["(ויקרא", "א,", "ג)", "יקריב", "אותו", "מלמד", "שכופין", "אותו", "יכול", "בעל", "כרחו", "תלמוד", "לומר", "לרצונו"]
def paragraph2 : List String := ["הא", "כיצד", "כופין", "אותו", "עד", "שיאמר", "רוצה", "אני", "ואמאי", "הא", "בלביה", "לא", "ניחא", "ליה", "אלא", "לאו", "משום", "דאמרינן", "דברים", "שבלב", "אינן", "דברים", "ודילמא", "שאני", "התם", "דאנן", "סהדי", "דניחא", "ליה", "בכפרה"]

def words : List String := paragraph1 ++ paragraph2
abbrev valid3158 (saysWilling : Bool) : Bool := saysWilling

theorem textualCase  :
    ((words.drop 3).take 5 = ["יקריב", "אותו", "מלמד", "שכופין", "אותו"]) ∧
    (valid3158 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 6 = ["כופין", "אותו", "עד", "שיאמר", "רוצה", "אני"]) ∧
    (valid3158 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CoercedUntilHeSaysIWant
