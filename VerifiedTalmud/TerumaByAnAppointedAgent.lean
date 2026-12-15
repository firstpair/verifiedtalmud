import VerifiedTalmud.Catalog
/-! 22a:5–7. The first flag says better produce than his was found, the second that the owner himself gathered and added. Either one shows the owner was pleased, so the teruma stands. The first flag says the owner appointed him agent, the second that better produce was found. Only an appointed agent can separate teruma, and his choice of better produce counts when the owner’s words show he wanted that; without appointment nothing helps. -/
namespace Talmud.TerumaByAnAppointedAgent
open Catalog

def paragraph5 : List String := ["ת\"ש", "כיצד", "אמרו", "התורם", "שלא", "מדעת", "תרומתו", "תרומה", "הרי", "שירד", "לתוך", "שדה", "חבירו", "וליקט", "ותרם", "שלא", "ברשות", "אם", "חושש", "משום", "גזל", "אין", "תרומתו", "תרומה", "ואם", "לאו", "תרומתו", "תרומה"]
def paragraph6 : List String := ["ומנין", "הוא", "יודע", "אם", "חושש", "משום", "גזל", "ואם", "לאו", "הרי", "שבא", "בעל", "הבית", "ומצאו", "ואמר", "לו", "כלך", "אצל", "יפות", "אם", "נמצאו", "יפות", "מהן", "תרומתו", "תרומה", "ואם", "לאו", "אין", "תרומתו", "תרומה", "ליקטו", "הבעלים", "והוסיפו", "עליהן", "בין", "כך", "ובין", "כך", "תרומתו", "תרומה"]
def paragraph7 : List String := ["וכי", "נמצאו", "יפות", "מהן", "תרומתו", "תרומה", "אמאי", "בעידנא", "דתרם", "הא", "לא", "הוה", "ידע", "תרגמה", "רבא", "אליבא", "דאביי", "דשויה", "שליח"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev terumaStands (betterFound ownerAdded : Bool) : Bool := betterFound || ownerAdded
abbrev agentTeruma (appointed betterFound : Bool) : Bool := appointed && betterFound

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 81).take 2 = ["תרגמה", "רבא"]) else
  if p = «abaye» then decide ((words.drop 83).take 2 = ["אליבא", "דאביי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 58).take 4 = ["ליקטו", "הבעלים", "והוסיפו", "עליהן"]) ∧
    (terumaStands b true = true ∧ terumaStands false false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 85).take 2 = ["דשויה", "שליח"]) ∧
    (agentTeruma false b = false ∧ agentTeruma true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TerumaByAnAppointedAgent
