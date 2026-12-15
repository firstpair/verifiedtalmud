import VerifiedTalmud.Catalog
/-! 17a:13–14. The first answer proposes changing the action described while retaining the reference to lamplight. The second answer proposes a parallel change in a statement of disapproval. Compare the referents independently of the different judgments. -/
namespace Talmud.LampLightAndTheTwoProposedReadings
open Catalog

def paragraph13 : List String := ["תנן", "או", "תשמש", "לאור", "הנר", "אימא", "תבדוק", "לאור", "הנר"]
def paragraph14 : List String := ["ת\"ש", "אע\"פ", "שאמרו", "המשמש", "מטתו", "לאור", "הנר", "הרי", "זה", "מגונה", "אימא", "הבודק", "מטתו", "לאור", "הנר", "הרי", "זה", "מגונה"]

def words : List String := paragraph13 ++ paragraph14
inductive Act where | relations | inspection deriving DecidableEq
open Act
abbrev refersTo (amended : Bool) := if amended then inspection else relations

theorem textualCase (m : Bool) :
    ((words.drop 1).take 8 = ["או", "תשמש", "לאור", "הנר", "אימא", "תבדוק", "לאור", "הנר"]) ∧
    (refersTo m = inspection ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 12).take 7 = ["המשמש", "מטתו", "לאור", "הנר", "הרי", "זה", "מגונה"] ∧
     (words.drop 19).take 8 = ["אימא", "הבודק", "מטתו", "לאור", "הנר", "הרי", "זה", "מגונה"]) ∧
    (refersTo a = refersTo b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.LampLightAndTheTwoProposedReadings
