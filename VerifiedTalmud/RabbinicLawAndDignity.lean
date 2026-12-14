import VerifiedTalmud.Catalog
/-! 19b:10–11. The flags mark a rabbinic rule and a case touching a person’s dignity. Rav Kahana and Rav bar Sheva are not modeled. The permission is given for the sake of his honor. -/
namespace Talmud.RabbinicLawAndDignity
open Catalog

def paragraph10 : List String := ["ואמאי", "לימא", "אין", "חכמה", "ואין", "תבונה", "ואין", "עצה", "לנגד", "ה'", "תרגמה", "רב", "בר", "שבא", "קמיה", "דרב", "כהנא", "בלאו", "(דברים", "יז,", "יא)", "דלא", "תסור", "אחיכו", "עליה", "לאו", "דלא", "תסור", "דאורייתא", "היא"]
def paragraph11 : List String := ["אמר", "רב", "כהנא", "גברא", "רבה", "אמר", "מילתא", "לא", "תחיכו", "עליה", "כל", "מילי", "דרבנן", "אסמכינהו", "על", "לאו", "דלא", "תסור", "ומשום", "כבודו", "שרו", "רבנן"]

def words : List String := paragraph10 ++ paragraph11
abbrev setAside (rabbinic dignity : Bool) := rabbinic && dignity

theorem textualCase (r : Bool) :
    ((words.drop 40).take 8 = ["כל", "מילי", "דרבנן", "אסמכינהו", "על", "לאו", "דלא", "תסור"]) ∧
    (setAside r true = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (d : Bool) :
    ((words.drop 48).take 4 = ["ומשום", "כבודו", "שרו", "רבנן"]) ∧
    (setAside true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RabbinicLawAndDignity
