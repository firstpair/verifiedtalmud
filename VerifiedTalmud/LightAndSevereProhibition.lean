import VerifiedTalmud.Catalog
/-! 95a:2. The flag says whether the prohibition is severe. A fortiori forbidden. -/
namespace Talmud.LightAndSevereProhibition
open Catalog

def words : List String := ["שיכול", "והלא", "דין", "הוא", "ומה", "במקום", "שבא", "על", "איסור", "קל", "נאסר", "האוסר", "מקום", "שבא", "על", "איסור", "חמור", "אינו", "דין", "שנאסר", "האוסר"]

abbrev forbidden3263 (severe : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["שיכול", "והלא", "דין", "הוא"]) ∧
    (forbidden3263 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 9 = ["מקום", "שבא", "על", "איסור", "חמור", "אינו", "דין", "שנאסר", "האוסר"]) ∧
    (forbidden3263 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LightAndSevereProhibition
