import VerifiedTalmud.Catalog
/-! 51a:1–2. The first flag selects the view of the judges of the exile, the second records that the husband used his wife’s field. The flags record her right to sustenance and that he designated another field for it. Only when no other field was designated is her eating plainly sustenance; the mishna is needed for the other case. -/
namespace Talmud.JudgesOfTheExileAndTheWife
open Catalog

def paragraph1 : List String := ["ודייני", "גולה", "אמרו", "מחזיקין", "אמר", "רב", "הלכה", "כדייני", "גולה", "אמרו", "ליה", "רב", "כהנא", "ורב", "אסי", "לרב", "הדר", "ביה", "מר", "משמעתיה", "אמר", "להו", "מסתברא", "אמרי", "כדרב", "יוסף:"]
def paragraph2 : List String := ["ולא", "לאשה", "בנכסי", "בעלה", "וכו':", "פשיטא", "כיון", "דאית", "לה", "מזוני", "מזוני", "הוא", "דקא", "אכלה", "לא", "צריכא", "דיחד", "לה", "ארעא", "אחריתי", "למזונה"]

def words : List String := paragraph1 ++ paragraph2
abbrev establishes (followsExile husbandUsesWifesField : Bool) := !husbandUsesWifesField || followsExile
abbrev obvious (sustenanceRight designatedOther : Bool) := sustenanceRight && !designatedOther

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 4).take 5 = ["אמר", "רב", "הלכה", "כדייני", "גולה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 4).take 5 = ["אמר", "רב", "הלכה", "כדייני", "גולה"]) ∧
    (establishes true h = true ∧ (establishes false h = true ↔ h = false)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s d : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 40).take 7 = ["לא", "צריכא", "דיחד", "לה", "ארעא", "אחריתי", "למזונה"]) ∧
    (obvious s d = true ↔ s = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

end Talmud.JudgesOfTheExileAndTheWife
