import VerifiedTalmud.Catalog
/-! 144b:1–3. The first flag says he was taken into the king’s service, the second that he fell ill. Service falls to the common fund; healing is paid from his own. The first flag says he was appointed because of the brothers, the second that he is sharper than they. Appointment because of the brothers benefits them even if he is sharper; appointment on his own account is his. -/
namespace Talmud.BrotherTakenIntoRoyalService
open Catalog

def paragraph1 : List String := ["מתני׳", "אחין", "השותפין", "שנפל", "אחד", "מהן", "לאומנות", "נפל", "לאמצע", "חלה", "ונתרפא", "נתרפא", "משל", "עצמו:"]
def paragraph2 : List String := ["גמ׳", "תנא", "האי", "אומנות", "לאומנות", "המלך", "תנו", "רבנן", "אחד", "מן", "האחין", "שמינוהו", "גבאי", "או", "פולמוסטוס", "אם", "מחמת", "האחין", "לאחין", "אם", "מחמת", "עצמו", "לעצמו"]
def paragraph3 : List String := ["אם", "מחמת", "אחין", "לאחין", "פשיטא", "לא", "צריכא", "דחריף", "טפי", "מהו", "דתימא", "חורפיה", "גרים", "ליה", "קא", "משמע", "לן"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev partnershipBears (royalService illness : Bool) : Bool := royalService && !illness
abbrev profitToBrothers (becauseOfBrothers sharper : Bool) : Bool := becauseOfBrothers || (sharper && becauseOfBrothers)

theorem textualCase  :
    ((words.drop 7).take 7 = ["נפל", "לאמצע", "חלה", "ונתרפא", "נתרפא", "משל", "עצמו:"]) ∧
    (partnershipBears true false = true ∧ partnershipBears false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 29).take 8 = ["אם", "מחמת", "האחין", "לאחין", "אם", "מחמת", "עצמו", "לעצמו"]) ∧
    (profitToBrothers a b = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BrotherTakenIntoRoyalService
