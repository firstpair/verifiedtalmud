import VerifiedTalmud.Catalog
/-! 110b:9–10. Land for improvement. Designated collateral. -/
namespace Talmud.DesignatedCollateral
open Catalog

def paragraph9 : List String := ["וכי", "לא", "מסיק", "שיעור", "ארעא", "ושבחא", "דיהיב", "ליה", "זוזי", "ללוקח", "ומסלק", "ליה", "הניחא", "למ\"ד", "אי", "אית", "[ליה]", "זוזי", "ללוקח", "לא", "מצי", "מסלק", "ליה", "לבעל", "חוב", "שפיר", "אלא", "למ\"ד", "אית", "ליה", "זוזי", "ללוקח", "מצי", "מסלק", "ליה", "לבעל", "חוב", "ונימא", "ליה", "אי", "הוו", "לי", "זוזי", "הוה", "מסליקנא", "לך", "מכולא", "ארעא", "השתא", "דלית", "לי", "זוזי", "הב", "לי", "גריוא", "דארעא", "בארעאי", "שיעור", "שבחאי"]
def paragraph10 : List String := ["הכא", "במאי", "עסקינן", "כגון", "דשויא", "ניהליה", "אפותיקי", "דא\"ל", "לא", "יהא", "לך", "פרעון", "אלא", "מזו:"]

def words : List String := paragraph9 ++ paragraph10
abbrev onlyThis4311 : Bool := true

theorem textualCase  :
    ((words.drop 52).take 7 = ["הב", "לי", "גריוא", "דארעא", "בארעאי", "שיעור", "שבחאי"]) ∧
    (onlyThis4311 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 67).take 6 = ["לא", "יהא", "לך", "פרעון", "אלא", "מזו:"]) ∧
    (onlyThis4311 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DesignatedCollateral
