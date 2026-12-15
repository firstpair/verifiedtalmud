import VerifiedTalmud.Catalog
/-! 10a:16–17. A reed placed in the middle would leave two openings of ten cubits each. The flags mark that Levi taught the baraita and that he ruled against it. Levi (and Shmuel in his name) says the halakha does not follow that teaching. Levi here is the Amora Levi ben Sisi. -/
namespace Talmud.ReedInTheMiddleOfAWideAlley
open Catalog

def paragraph16 : List String := ["תני", "לוי", "מבוי", "שהוא", "רחב", "עשרים", "אמה", "נועץ", "קנה", "באמצעיתו", "ודיו", "הוא", "תני", "לה", "והוא", "אמר", "לה", "דאין", "הלכה", "כאותה", "משנה", "איכא", "דאמרי", "אמר", "שמואל", "משמיה", "דלוי", "אין", "הלכה", "כאותה", "משנה"]
def paragraph17 : List String := ["אלא", "היכי", "עביד", "אמר", "שמואל", "משמיה", "דלוי"]

def words : List String := paragraph16 ++ paragraph17
abbrev eachPart (width : Nat) : Nat := width / 2
abbrev reedSuffices (leviTaught leviRejects : Bool) : Bool := leviTaught && !leviRejects

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 1).take 1 = ["לוי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 24).take 1 = ["שמואל"]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 8 = ["מבוי", "שהוא", "רחב", "עשרים", "אמה", "נועץ", "קנה", "באמצעיתו"]) ∧
    (w = 20 → eachPart w = 10) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  rfl

theorem consequence (t r : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 27).take 4 = ["אין", "הלכה", "כאותה", "משנה"]) ∧
    (reedSuffices t r = true ↔ t = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases r <;> decide

end Talmud.ReedInTheMiddleOfAWideAlley
