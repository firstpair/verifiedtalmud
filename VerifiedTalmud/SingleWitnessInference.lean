import VerifiedTalmud.Catalog
/-! 94a:8–9. A true flag means a single witness is accepted where the prohibition is the graver one. A true flag means careful inquiry before remarriage. The same concern is raised for both. -/
namespace Talmud.SingleWitnessInference
open Catalog

def paragraph8 : List String := ["רבא", "אמר", "עד", "אחד", "נאמן", "ביבמה", "מק\"ו", "לאיסור", "כרת", "התרת", "לאיסור", "לאו", "לא", "כל", "שכן", "א\"ל", "ההוא", "מרבנן", "לרבא", "היא", "עצמה", "תוכיח", "דלאיסור", "כרת", "התרת", "לאיסור", "לאו", "לא", "התרת"]
def paragraph9 : List String := ["ואלא", "איהי", "מ\"ט", "לא", "מהימנא", "דכיון", "דזימנין", "דסניא", "ליה", "לא", "דייקא", "ומינסבא", "עד", "אחד", "נמי", "דכיון", "דזמנין", "דסניא", "ליה", "לא", "דייקא", "ומינסבא:"]

def words : List String := paragraph8 ++ paragraph9
abbrev permitsLesser (permitsGraver : Bool) := permitsGraver
abbrev trusted (careful : Bool) := careful

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 8 = ["לאיסור", "כרת", "התרת", "לאיסור", "לאו", "לא", "כל", "שכן"]) ∧
    (permitsLesser k = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 34).take 7 = ["דכיון", "דזימנין", "דסניא", "ליה", "לא", "דייקא", "ומינסבא"]) ∧
    (trusted a = trusted b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SingleWitnessInference
