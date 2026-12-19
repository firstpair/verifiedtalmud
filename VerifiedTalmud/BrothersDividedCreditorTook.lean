import VerifiedTalmud.Catalog
/-! 9a:12–13. Not compensated. Creditor took one. -/
namespace Talmud.BrothersDividedCreditorTook
open Catalog

def paragraph12 : List String := ["איכא", "דאמרי", "אדרבה", "לאידך", "גיסא", "דא\"ל", "להכי", "שקלי", "כספים", "דאי", "מגנבי", "לא", "משתלמנא", "מינך", "ולהכי", "שקלת", "ארעא", "דאי", "מטרפא", "לא", "משתלמא", "לך", "מידי", "מינאי"]
def paragraph13 : List String := ["אלא", "לשני", "אחים", "שחלקו", "ובא", "בעל", "חוב", "ונטל", "חלקו", "של", "אחד", "מהן"]

def words : List String := paragraph12 ++ paragraph13
abbrev shared4426 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 8 = ["להכי", "שקלי", "כספים", "דאי", "מגנבי", "לא", "משתלמנא", "מינך"]) ∧
    (shared4426 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 11 = ["לשני", "אחים", "שחלקו", "ובא", "בעל", "חוב", "ונטל", "חלקו", "של", "אחד", "מהן"]) ∧
    (shared4426 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BrothersDividedCreditorTook
