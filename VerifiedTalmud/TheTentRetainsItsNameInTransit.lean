import VerifiedTalmud.Catalog
/-! 61b:1–3. The intervening paragraph frames this as a supposition displaced by the teaching. The case concerns the stage before removal of the altar. The exposition repeats the two-word designation after the second motion verb. -/
namespace Talmud.TheTentRetainsItsNameInTransit
open Catalog

def paragraph1 : List String := ["ולאחר", "שיפרקו", "הלוים", "את", "המשכן"]
def paragraph2 : List String := ["מהו", "דתימא", "איפסיל", "להו", "ביוצא", "קא", "משמע", "לן"]
def paragraph3 : List String := ["ואימא", "הכי", "נמי", "אמר", "קרא", "(במדבר", "ב,", "יז)", "ונסע", "אהל", "מועד", "אף", "על", "פי", "שנסע", "אהל", "מועד", "הוא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev title69 (motion : String) := (paragraph3.drop (paragraph3.idxOf motion + 1)).take 2

theorem textualCase  :
    ((words.drop 0).take 5 = ["ולאחר", "שיפרקו", "הלוים", "את", "המשכן"] ∧
     (words.drop 7).take 6 = ["איפסיל", "להו", "ביוצא", "קא", "משמע", "לן"]) ∧
    (paragraph2.take 2 = ["מהו","דתימא"] ∧ paragraph2.drop 5 = ["קא","משמע","לן"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 10 = ["ונסע", "אהל", "מועד", "אף", "על", "פי", "שנסע", "אהל", "מועד", "הוא"]) ∧
    (title69 "ונסע" = ["אהל","מועד"] ∧ title69 "שנסע" = title69 "ונסע" ∧ paragraph3.getLast? = some "הוא") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTentRetainsItsNameInTransit
