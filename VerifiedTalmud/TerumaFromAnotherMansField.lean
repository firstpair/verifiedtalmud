import VerifiedTalmud.Catalog
/-! 52b:5–6. The flags mark that better produce than what he took was found, and that the owners were gathering and adding. Where there is a concern of robbery, his teruma is not teruma. If the owners gathered and added, his teruma is valid either way; if better produce was found when the owner said “go to the better ones”, it is valid too. -/
namespace Talmud.TerumaFromAnotherMansField
open Catalog

def paragraph5 : List String := ["דתניא", "כיצד", "אמרו", "תורם", "שלא", "מדעת", "תרומתו", "תרומה", "הרי", "שירד", "לתוך", "שדה", "חבירו", "וליקט", "ותרם", "שלא", "ברשות", "אם", "חושש", "משום", "גזל", "אין", "תרומתו", "תרומה", "ואם", "לאו", "תרומתו", "תרומה"]
def paragraph6 : List String := ["ומנין", "היה", "יודע", "אם", "חושש", "משום", "גזל", "אם", "לאו", "הרי", "שבא", "בעל", "הבית", "ומצאו", "ואמר", "לו", "כלך", "אצל", "יפות", "אם", "נמצאו", "יפות", "מהם", "תרומתו", "תרומה", "ואם", "לאו", "אין", "תרומתו", "תרומה", "היו", "הבעלים", "מלקטים", "ומוסיפים", "בין", "כך", "ובין", "כך", "תרומתו", "תרומה"]

def words : List String := paragraph5 ++ paragraph6
abbrev valid (betterFound ownersAdding : Bool) : Bool := betterFound || ownersAdding
abbrev robberyConcern (betterFound ownersAdding : Bool) : Bool := !valid betterFound ownersAdding

theorem textualCase  :
    ((words.drop 17).take 7 = ["אם", "חושש", "משום", "גזל", "אין", "תרומתו", "תרומה"]) ∧
    (robberyConcern false false = true ∧ valid false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b a : Bool) :
    ((words.drop 58).take 10 = ["היו", "הבעלים", "מלקטים", "ומוסיפים", "בין", "כך", "ובין", "כך", "תרומתו", "תרומה"]) ∧
    (valid b true = true ∧ valid true a = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

end Talmud.TerumaFromAnotherMansField
