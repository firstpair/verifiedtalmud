import VerifiedTalmud.Catalog
/-! 43a:12–13. No one. The flag says whether the value decreased. That would be Beit Shammai’s view. -/
namespace Talmud.ValueAtRemoval
open Catalog

def paragraph12 : List String := ["תנן", "בית", "הלל", "אומרים", "כשעת", "הוצאה", "מאי", "כשעת", "הוצאה", "אילימא", "כשעת", "הוצאה", "מן", "העולם"]
def paragraph13 : List String := ["ובמאי", "אי", "בחסר", "מי", "איכא", "למ\"ד", "והא", "תנן", "כל", "הגזלנין", "משלמין", "כשעת", "הגזילה", "ואי", "ביתר", "היינו", "ב\"ש"]

def words : List String := paragraph12 ++ paragraph13
abbrev pays2304 (decreased : Bool) : String := if decreased then "theft" else "removal"

theorem textualCase  :
    ((words.drop 22).take 5 = ["כל", "הגזלנין", "משלמין", "כשעת", "הגזילה"]) ∧
    (pays2304 true = "theft") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 4 = ["ואי", "ביתר", "היינו", "ב\"ש"]) ∧
    (pays2304 false = "removal") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ValueAtRemoval
