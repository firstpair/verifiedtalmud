import VerifiedTalmud.Catalog
/-! 14a:1–2. Restrict mixing to solids here. Following Shezuri alone leaves the explanation open. Treat the two rulings as alternatives in this case. Test both against the combined teachings. -/
namespace Talmud.ShezuriAndSolidMixing
open Catalog

def paragraph1 : List String := ["וצריכא", "דאי", "אשמעינן", "הלכה", "כר\"ש", "שזורי", "ה\"א", "משום", "דקסבר", "יש", "בילה", "קמ\"ל", "לכל", "אין", "בילה"]
def paragraph2 : List String := ["ואי", "אשמעינן", "לכל", "אין", "בילה", "ה\"א", "כרבנן", "ס\"ל", "קמ\"ל", "הלכה", "כר\"ש", "שזורי"]

def words : List String := paragraph1 ++ paragraph2
abbrev compatible (shezuri mixing : Bool) := shezuri && !mixing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-shezuri» then decide ((words.drop 4).take 2 = ["כר\"ש", "שזורי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-shimon-shezuri» = true ∧
     (words.drop 6).take 9 = ["ה\"א", "משום", "דקסבר", "יש", "בילה", "קמ\"ל", "לכל", "אין", "בילה"]) ∧
    (compatible true m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-shimon-shezuri» = true ∧
     (words.drop 20).take 7 = ["ה\"א", "כרבנן", "ס\"ל", "קמ\"ל", "הלכה", "כר\"ש", "שזורי"]) ∧
    (compatible s false = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ShezuriAndSolidMixing
