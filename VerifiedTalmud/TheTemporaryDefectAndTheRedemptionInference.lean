import VerifiedTalmud.Catalog
/-! 37b:1–2. Formalize the argument as requiring the lesser threshold for redemption whenever the higher permission would follow from a defect. This compares tests across offering classes. A case passing the weaker test alone is consistent with the implication. It supplies a logical countermodel to its converse. -/
namespace Talmud.TheTemporaryDefectAndTheRedemptionInference
open Catalog

def paragraph1 : List String := ["נעקרו", "אין", "נפגמו", "ונגממו", "לא", "בעינא", "מום", "רע", "וליכא", "אי", "הכי", "מום", "עובר", "נמי", "אלמה", "תנן", "ולא", "מן", "העור"]
def paragraph2 : List String := ["מום", "עובר", "סברא", "הוא", "השתא", "מיפרק", "לא", "פרקינן", "עלויה", "משחט", "שחטינן", "עלויה", "דתניא", "(ויקרא", "כז,", "יא)", "ואם", "כל", "בהמה", "טמאה", "אשר", "לא", "יקריבו", "ממנה", "קרבן", "לה'", "בבעלי", "מומין", "הכתוב", "מדבר"]

def words : List String := paragraph1 ++ paragraph2
abbrev conforms (redeem slaughter : Bool) := !slaughter || redeem

theorem textualCase (s : Bool) :
    ((words.drop 19).take 4 = ["מום", "עובר", "סברא", "הוא"] ∧
     (words.drop 24).take 4 = ["מיפרק", "לא", "פרקינן", "עלויה"]) ∧
    (conforms false s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 23).take 8 = ["השתא", "מיפרק", "לא", "פרקינן", "עלויה", "משחט", "שחטינן", "עלויה"]) ∧
    (conforms true false = true ∧ conforms false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTemporaryDefectAndTheRedemptionInference
