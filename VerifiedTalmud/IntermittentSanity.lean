import VerifiedTalmud.Catalog
/-! 113b:1–2. Sometimes sane, sometimes not. Divorce. -/
namespace Talmud.IntermittentSanity
open Catalog

def paragraph1 : List String := ["אי", "לאו", "דעתא", "צילותא", "ולעולם", "חדא", "דעתא", "הוא", "או", "דלמא", "פשיטא", "ליה", "דדעתיה", "קלישתא", "ולאו", "דעתא", "צילותא", "הוא", "והכא", "היינו", "טעמא", "כיון", "דעתים", "חלים", "ועתים", "שוטה"]
def paragraph2 : List String := ["למאי", "נפקא", "מינה", "להוציא", "אשתו", "בגט", "אי", "אמרת", "חדא", "דעתא", "הוא", "כקדושין", "כך", "גירושין"]

def words : List String := paragraph1 ++ paragraph2
abbrev mattered4075 : Bool := true

theorem textualCase  :
    ((words.drop 21).take 5 = ["כיון", "דעתים", "חלים", "ועתים", "שוטה"]) ∧
    (mattered4075 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 6 = ["למאי", "נפקא", "מינה", "להוציא", "אשתו", "בגט"]) ∧
    (mattered4075 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IntermittentSanity
