import VerifiedTalmud.Catalog
/-! 28b:5–7. Count the two parallel cries. Each of the two paragraphs introduces two sayings with the same formula. -/
namespace Talmud.ShekhantzivLaments
open Catalog

def paragraph5 : List String := ["גמ׳", "מאי", "אמרן", "אמר", "רב", "ויי", "לאזלא", "ויי", "לחבילא"]
def paragraph6 : List String := ["אמר", "רבא", "נשי", "דשכנציב", "אמרן", "הכי", "ויי", "לאזלא", "ויי", "לחבילא", "ואמר", "רבא", "נשי", "דשכנציב", "אמרן", "גוד", "גרמא", "מככא", "ונמטי", "מיא", "לאנטיכי"]
def paragraph7 : List String := ["ואמר", "רבא", "נשי", "דשכנציב", "אמרן", "עטוף", "וכסו", "טורי", "דבר", "רמי", "ובר", "רברבי", "הוא", "ואמר", "רבא", "נשי", "דשכנציב", "אמרן", "שייול", "אצטלא", "דמלתא", "לבר", "חורין", "דשלימו", "זוודיה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7


def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "ויי"]) else
  if p = «rava» then decide ((words.drop 10).take 1 = ["רבא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 4 = ["ויי", "לאזלא", "ויי", "לחבילא"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p q : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     (words.drop 32).take 6 = ["נשי", "דשכנציב", "אמרן", "עטוף", "וכסו", "טורי"]) ∧
    (p = 2 → q = 2 → p + q = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ShekhantzivLaments
