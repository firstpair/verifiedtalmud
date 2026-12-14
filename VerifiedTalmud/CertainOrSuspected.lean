import VerifiedTalmud.Catalog
/-! 14a:11. Grade two is definite impurity and grade one a suspected one. The objection of Rav Shimi bar Ḥiyya, who has no catalog entry, recalls a ruling of suspicion only. -/
namespace Talmud.CertainOrSuspected
open Catalog

def words : List String := ["אתמר", "בדקה", "בעד", "הבדוק", "לה", "וטחתו", "בירכה", "ולמחר", "מצאה", "עליה", "דם", "אמר", "רב", "טמאה", "נדה", "א\"ל", "רב", "שימי", "בר", "חייא", "והא", "חוששת", "אמרת", "לן"]

abbrev status (certain : Bool) : Nat := if certain then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 11).take 3 = ["אמר", "רב", "טמאה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 11).take 4 = ["אמר", "רב", "טמאה", "נדה"]) ∧
    (status c = 2 ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 20).take 4 = ["והא", "חוששת", "אמרת", "לן"]) ∧
    (status a = status b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.CertainOrSuspected
