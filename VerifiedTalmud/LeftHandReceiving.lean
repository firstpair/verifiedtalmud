import VerifiedTalmud.Catalog
/-! 24a:15. A true flag means the word hand is written about that rite. Rava explains why receiving with the left is valid. This is Rava’s restatement of the reasoning, which keeps the verbal analogy. -/
namespace Talmud.LeftHandReceiving
open Catalog

def words : List String := ["אלא", "אמר", "רבא", "לעולם", "אית", "ליה", "ג\"ש", "והכי", "קאמר", "וכי", "נאמרה", "יד", "בקבלה", "הואיל", "ולא", "נאמר'", "יד", "בקבלה", "אלא", "אצבע", "ואי", "אפשר", "לקבלה", "באצבע", "קיבל", "בשמאל", "כשר"]

abbrev rightRequired (handStated : Bool) := handStated

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 20).take 7 = ["ואי", "אפשר", "לקבלה", "באצבע", "קיבל", "בשמאל", "כשר"]) ∧
    (rightRequired false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (h : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 4 = ["וכי", "נאמרה", "יד", "בקבלה"]) ∧
    (rightRequired h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.LeftHandReceiving
