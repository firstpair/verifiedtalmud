import VerifiedTalmud.Catalog
/-! 85b:1–3. The flag says whether the field was cultivated. He plows half and sows half. -/
namespace Talmud.PlowingTwice
open Catalog

def paragraph1 : List String := ["ברייתא", "קתני", "שונה"]
def paragraph2 : List String := ["הא", "לא", "קשיא", "כאן", "בעבודה", "כאן", "בשאינה", "עבודה"]
def paragraph3 : List String := ["מאי", "הוי", "עלה", "תא", "שמע", "דתניא", "ניר", "חציה", "וזורע", "חציה", "ניר", "חציה", "וזורע", "חציה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev plowsAgain2279 (worked : Bool) := !worked

theorem textualCase  :
    ((words.drop 6).take 5 = ["כאן", "בעבודה", "כאן", "בשאינה", "עבודה"]) ∧
    (plowsAgain2279 true = false ∧ plowsAgain2279 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 4 = ["ניר", "חציה", "וזורע", "חציה"]) ∧
    (plowsAgain2279 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PlowingTwice
