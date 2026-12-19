import VerifiedTalmud.Catalog
/-! 70a:1, 70a:2. Hold participation in the courtyard arrangement fixed as in the mishnah. Two unjoined residents may renounce to one eligible recipient. A preventive ban because of the reverse case is rejected. Count both unjoined residents as recipients in the proposed sequence. Making the first an intermediary does not repair this case for any positive number ceding. -/
namespace Talmud.TransferOneWay
open Catalog

def paragraph1 : List String := ["ליגזר", "דילמא", "אתי", "לבטולי", "להו", "קמ\"ל:"]
def paragraph2 : List String := ["ואין", "נוטלין", "רשות:", "למה", "לי", "לא", "צריכא", "אף", "על", "גב", "דאמרי", "ליה", "קני", "על", "מנת", "להקנות"]

def words : List String := paragraph1 ++ paragraph2
def context69bp21 : List String := ["סיפא", "איצטריכא", "ליה", "שנים", "נותנין", "רשות", "הא", "נמי", "פשיטא", "מהו", "דתימא"]
def effective (donors recipients : Nat) (_passOn : Bool) :=
  decide (0 < donors ∧ recipients = 1)

theorem asymmetry  :
    ((words.drop 0).take 5 = ["ליגזר", "דילמא", "אתי", "לבטולי", "להו"]) ∧
    (((context69bp21.drop 3).take 3 = ["שנים", "נותנין", "רשות"]) ∧ (effective 2 1 false = true ∧ effective 1 2 false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem intermediary (n : Nat) :
    ((words.drop 18).take 4 = ["קני", "על", "מנת", "להקנות"]) ∧
    (0 < n → effective n 2 true = false ∧ effective n 1 false = true) := by
  refine ⟨by decide, ?_⟩
  simp [effective]

end Talmud.TransferOneWay
