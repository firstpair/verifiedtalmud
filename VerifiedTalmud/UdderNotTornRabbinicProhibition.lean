import VerifiedTalmud.Catalog
/-! 109b:5–6. The flags mark a Torah violation and a rabbinic prohibition. There is no Torah violation but it is still forbidden. The flags mark a Torah violation and a rabbinic prohibition. By right there is not even a rabbinic prohibition for the udder; the wording follows the heart clause. Flogging needs a Torah violation. -/
namespace Talmud.UdderNotTornRabbinicProhibition
open Catalog

def paragraph5 : List String := ["ואיכא", "דאמרי", "א\"ר", "זירא", "אמר", "רב", "אינו", "עובר", "עליו", "ואסור", "לימא", "מסייע", "ליה", "אינו", "עובר", "עליו", "מיעבר", "הוא", "דלא", "עבר", "הא", "איסורא", "איכא"]
def paragraph6 : List String := ["בדין", "הוא", "דאיסורא", "נמי", "ליכא", "ואיידי", "דבעא", "למיתנא", "סיפא", "הלב", "קורעו", "ומוציא", "את", "דמו", "לא", "קרעו", "אינו", "עובר", "עליו", "דהתם", "מיעבר", "הוא", "דלא", "עבר", "הא", "איסורא", "איכא", "תנא", "נמי", "רישא", "אינו", "עובר", "עליו"]

def words : List String := paragraph5 ++ paragraph6
abbrev forbidden (torahViolation rabbinic : Bool) : Bool := torahViolation || rabbinic
abbrev flogged (torahViolation rabbinic : Bool) : Bool := torahViolation && !rabbinic

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 3).take 1 = ["זירא"]) else
  if p = «rav» then decide ((words.drop 5).take 1 = ["רב"]) else
  false

theorem textualCase (t r : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     (words.drop 4).take 6 = ["אמר", "רב", "אינו", "עובר", "עליו", "ואסור"]) ∧
    (forbidden t r = true ↔ t = true ∨ r = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases r <;> decide

theorem consequence (t r : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     (words.drop 23).take 5 = ["בדין", "הוא", "דאיסורא", "נמי", "ליכא"]) ∧
    (flogged t r = true ↔ t = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases r <;> decide

end Talmud.UdderNotTornRabbinicProhibition
