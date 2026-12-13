import VerifiedTalmud.Catalog
/-! 14a:14–15. Represent the two accounts of where the disagreement lies. For every width, exactly one places the board in the disputed range. Measure width in whole handbreadths. Adding one unit crosses the boundary under both descriptions precisely when starting at three. The concluding reply attributes the last clause to Meir. -/
namespace Talmud.ShmuelAndTheFourHandbreadthBoard
open Catalog

def paragraph14 : List String := ["תנן", "נתן", "עליה", "נסר", "שהוא", "רחב", "ארבעה", "טפחים", "כשרה", "ובלבד", "שלא", "יישן", "תחתיו", "בשלמא", "לשמואל", "דאמר", "בשאין", "בהן", "ארבעה", "מחלוקת", "אבל", "יש", "בהן", "ארבעה", "דברי", "הכל", "פסולה", "משום", "הכי", "לא", "יישן", "תחתיו", "אלא", "לרב", "דאמר", "בשיש", "בהן", "ארבעה", "מחלוקת", "אבל", "אין", "בהן", "ארבעה", "דברי", "הכל", "כשרה", "לר'", "יהודה", "אמאי", "לא", "יישן", "תחתיו"]
def paragraph15 : List String := ["מי", "סברת", "דברי", "הכל", "היא", "סיפא", "אתאן", "לרבי", "מאיר"]

def words : List String := paragraph14 ++ paragraph15
abbrev disputed (shmuel : Bool) (width : Nat) := if shmuel then width < 4 else 4 ≤ width

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 14).take 1 = ["לשמואל"]) else
  if p = «rav» then decide ((words.drop 33).take 1 = ["לרב"]) else
  if p = «rabbi-meir» then decide ((words.drop 60).take 1 = ["מאיר"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 16).take 4 = ["בשאין", "בהן", "ארבעה", "מחלוקת"] ∧
     (words.drop 35).take 4 = ["בשיש", "בהן", "ארבעה", "מחלוקת"]) ∧
    (disputed true n ↔ ¬ disputed false n) := by
  refine ⟨by decide, ?_⟩
  simp [disputed]

theorem consequence (n : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 7 = ["נתן", "עליה", "נסר", "שהוא", "רחב", "ארבעה", "טפחים"] ∧
     (words.drop 57).take 4 = ["סיפא", "אתאן", "לרבי", "מאיר"]) ∧
    ((disputed true n ∧ disputed false (n+1)) ↔ n = 3) := by
  refine ⟨by decide, ?_⟩
  simp [disputed]; omega

end Talmud.ShmuelAndTheFourHandbreadthBoard
