import VerifiedTalmud.Catalog
/-! 28b:1–3. Not presumption. For him. -/
namespace Talmud.PresumptionWithoutClaim
open Catalog

def paragraph1 : List String := ["ואידך", "כי", "לא", "נגח", "מאי", "לשלם", "הכא", "כיון", "דאכלה", "תלת", "שני", "קיימא", "לה", "ברשותיה"]
def paragraph2 : List String := ["אלא", "מעתה", "חזקה", "שאין", "עמה", "טענה", "תיהוי", "חזקה", "אלמה", "תנן", "כל", "חזקה", "שאין", "עמה", "טענה", "אינה", "חזקה"]
def paragraph3 : List String := ["טעמא", "מאי", "דאמרינן", "דלמא", "כדקאמר", "השתא", "איהו", "לא", "טעין", "אנן", "ליטעון", "ליה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev valid5253 : Bool := false

theorem textualCase  :
    ((words.drop 24).take 7 = ["כל", "חזקה", "שאין", "עמה", "טענה", "אינה", "חזקה"]) ∧
    (valid5253 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 37).take 6 = ["איהו", "לא", "טעין", "אנן", "ליטעון", "ליה"]) ∧
    (valid5253 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PresumptionWithoutClaim
