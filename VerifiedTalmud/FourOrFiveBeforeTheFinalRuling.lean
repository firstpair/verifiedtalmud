import VerifiedTalmud.Catalog
/-! 69a:1–2. Fourfold or fivefold: five for an ox, four for a sheep. The first flag marks slaughter, the second a final ruling ordering payment. “You must give” is not final, so a slaughter afterwards is still by a thief. -/
namespace Talmud.FourOrFiveBeforeTheFinalRuling
open Catalog

def paragraph1 : List String := ["חייב", "אתה", "ליתן", "לו", "טבח", "ומכר", "משלם", "תשלומי", "ארבעה", "וחמשה", "מ\"ט", "כיון", "דלא", "פסקה", "מילתא", "אכתי", "גנב", "הוא"]
def paragraph2 : List String := ["לא", "צריכא", "דאמרי", "ליה", "חייב", "אתה", "ליתן", "לו:"]

def words : List String := paragraph1 ++ paragraph2
abbrev payment (ox : Bool) : Nat := if ox then 5 else 4
abbrev stillThief (slaughtered finalRuling : Bool) : Bool := slaughtered && !finalRuling

theorem textualCase  :
    ((words.drop 4).take 6 = ["טבח", "ומכר", "משלם", "תשלומי", "ארבעה", "וחמשה"]) ∧
    (payment true = 5 ∧ payment false = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s f : Bool) :
    ((words.drop 18).take 7 = ["לא", "צריכא", "דאמרי", "ליה", "חייב", "אתה", "ליתן"]) ∧
    (stillThief s f = true ↔ s = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

end Talmud.FourOrFiveBeforeTheFinalRuling
