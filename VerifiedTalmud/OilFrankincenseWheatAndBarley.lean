import VerifiedTalmud.Catalog
/-! 15a:7–8. The first flag marks the sinner’s meal-offering, the second the sota’s. Grains: 0 wheat, 1 barley. The omer comes from barley yet requires oil and frankincense; the sinner’s offering comes from wheat yet lacks them. -/
namespace Talmud.OilFrankincenseWheatAndBarley
open Catalog

def paragraph7 : List String := ["כל", "המנחות", "כו'", "וכל", "המנחות", "טעונות", "שמן", "ולבונה", "והאיכא", "מנחת", "חוטא", "דרחמנא", "אמר", "(ויקרא", "ה,", "יא)", "לא", "ישים", "עליה", "שמן", "ולא", "יתן", "עליה", "לבונה"]
def paragraph8 : List String := ["הכי", "קאמר", "כל", "המנחות", "טעונות", "שמן", "ולבונה", "ובאות", "מן", "החיטין", "ובאות", "סלת", "מנחת", "חוטא", "אף", "על", "פי", "שאינה", "טעונה", "שמן", "ולבונה", "באה", "מן", "החטין", "ובאה", "סלת", "מנחת", "העומר", "אע\"פ", "שהיא", "באה", "מן", "השעורין", "טעונה", "שמן", "ולבונה", "ובאה", "גרש", "וזו", "אינה", "טעונה", "לא", "שמן", "ולא", "לבונה", "ובאה", "מן", "השעורין", "ובאה", "קמח"]

def words : List String := paragraph7 ++ paragraph8
abbrev requiresOil (sinner sota : Bool) : Bool := !sinner && !sota
abbrev grain (omer sota : Bool) : Nat := if omer || sota then 1 else 0

theorem textualCase (s : Bool) :
    ((words.drop 16).take 8 = ["לא", "ישים", "עליה", "שמן", "ולא", "יתן", "עליה", "לבונה"]) ∧
    (requiresOil s false = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 54).take 6 = ["באה", "מן", "השעורין", "טעונה", "שמן", "ולבונה"]) ∧
    (grain true false = 1 ∧ grain false false = 0 ∧ grain false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OilFrankincenseWheatAndBarley
