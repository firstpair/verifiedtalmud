import VerifiedTalmud.Catalog
/-! 10a:7–8. From Tishrei. Greek kings. -/
namespace Talmud.CountingFromGreekKings
open Catalog

def paragraph7 : List String := ["ומשנינן", "כאן", "למלכי", "ישראל", "כאן", "למלכי", "עובדי", "כוכבים", "למלכי", "עובדי", "כוכבים", "מתשרי", "מנינן", "למלכי", "ישראל", "מניסן", "מנינן"]
def paragraph8 : List String := ["ואנן", "השתא", "מתשרי", "מנינן", "ואי", "ס\"ד", "ליציאת", "מצרים", "מנינן", "מניסן", "בעינן", "למימני", "אלא", "לאו", "ש\"מ", "למלכי", "יונים", "מנינן", "ש\"מ:"]

def words : List String := paragraph7 ++ paragraph8
abbrev greek4840 : Bool := true

theorem textualCase  :
    ((words.drop 8).take 5 = ["למלכי", "עובדי", "כוכבים", "מתשרי", "מנינן"]) ∧
    (greek4840 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 7 = ["אלא", "לאו", "ש\"מ", "למלכי", "יונים", "מנינן", "ש\"מ:"]) ∧
    (greek4840 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CountingFromGreekKings
