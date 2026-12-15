import VerifiedTalmud.Catalog
/-! 68a:1–2. Assume a prior theft. The attempted transaction counts again even when title fails to pass. Compare a test that demands a completed transfer with one that counts the act of trying. -/
namespace Talmud.RavaAndTheIneffectiveSale
open Catalog

def paragraph1 : List String := ["מי", "איכא", "נשתרש", "אלא", "לאחר", "יאוש", "ואי", "ס\"ד", "יאוש", "קני", "אמאי", "משלם", "תשלומי", "ארבעה", "וחמשה", "שלו", "הוא", "טובח", "שלו", "הוא", "מוכר"]
def paragraph2 : List String := ["אמרי", "כדאמר", "רבא", "מפני", "ששנה", "בחטא", "הכא", "נמי", "מפני", "ששנה", "בחטא"]

def words : List String := paragraph1 ++ paragraph2
abbrev repeated (attempt _effective : Bool) := attempt
abbrev deepened (attempt effective : Bool) := attempt && effective

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 22).take 2 = ["כדאמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["מי", "איכא", "נשתרש"] ∧
     (words.drop 24).take 3 = ["מפני", "ששנה", "בחטא"]) ∧
    (repeated true false = true ∧ deepened true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a e : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 21).take 6 = ["אמרי", "כדאמר", "רבא", "מפני", "ששנה", "בחטא"]) ∧
    (repeated a e ≠ deepened a e ↔ a = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases e <;> decide

end Talmud.RavaAndTheIneffectiveSale
