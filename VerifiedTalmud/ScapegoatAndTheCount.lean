import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 55b:4–5. The scapegoat refutes the inference, so the verse is needed. The first word counts one and the second two more. -/
namespace Talmud.ScapegoatAndTheCount
open Catalog

def paragraph4 : List String := ["אמר", "רב", "יהודה", "מדסקרתא", "איצטריך", "סד\"א", "שעיר", "המשתלח", "יוכיח", "שגורם", "טומאה", "לאחרים", "והוא", "עצמו", "טהור", "ואי", "משום", "הזב", "את", "זובו", "למניינא", "הוא", "דאתא"]
def paragraph5 : List String := ["זוב", "חד", "זובו", "תרתי", "ובשלישי", "אקשיה", "רחמנא", "לנקבה"]

def words : List String := paragraph4 ++ paragraph5
abbrev derivedByInference (scapegoatCounters : Bool) := !scapegoatCounters

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-of-diskarta» then decide ((words.drop 2).take 2 = ["יהודה", "מדסקרתא"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-of-diskarta» = true ∧
     (words.drop 6).take 9 = ["שעיר", "המשתלח", "יוכיח", "שגורם", "טומאה", "לאחרים", "והוא", "עצמו", "טהור"]) ∧
    (derivedByInference true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (inPassage «rav-yehudah-of-diskarta» = true ∧
     (words.drop 23).take 8 = ["זוב", "חד", "זובו", "תרתי", "ובשלישי", "אקשיה", "רחמנא", "לנקבה"]) ∧
    (a = 1 → b = 2 → a + b = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ScapegoatAndTheCount
