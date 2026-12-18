import VerifiedTalmud.Catalog
/-! 15a:6–7. The flag says whether the court sold him; only then, for the first tanna. Heirs receive it like a hired worker’s wage; the creditor does not. -/
namespace Talmud.SeveranceGiftRecipients
open Catalog

def paragraph6 : List String := ["מ\"ט", "דתנא", "קמא", "דאמר", "מוכר", "עצמו", "אין", "מעניקין", "לו", "מיעט", "רחמנא", "גבי", "מכרוהו", "ב\"ד", "(דברים", "טו,", "יד)", "הענק", "תעניק", "לו", "לו", "ולא", "למוכר", "עצמו"]
def paragraph7 : List String := ["ואידך", "ההוא", "מיבעי", "ליה", "לו", "ולא", "ליורשיו", "יורשיו", "אמאי", "לא", "שכיר", "קרייה", "רחמנא", "מה", "שכיר", "פעולתו", "ליורשיו", "אף", "האי", "פעולתו", "ליורשיו", "אלא", "לו", "ולא", "לבעל", "חובו"]

def words : List String := paragraph6 ++ paragraph7
abbrev granted2370 (courtSold : Bool) : Bool := courtSold
abbrev recipient2370 (slave heirs creditor : Bool) : Bool := slave || heirs

theorem textualCase  :
    ((words.drop 17).take 7 = ["הענק", "תעניק", "לו", "לו", "ולא", "למוכר", "עצמו"]) ∧
    (granted2370 false = false ∧ granted2370 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 45).take 5 = ["אלא", "לו", "ולא", "לבעל", "חובו"]) ∧
    (recipient2370 false true false = true ∧ recipient2370 false false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeveranceGiftRecipients
