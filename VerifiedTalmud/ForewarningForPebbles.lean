import VerifiedTalmud.Catalog
/-! 19a:1–2. The flag picks the first view. A single occurrence. -/
namespace Talmud.ForewarningForPebbles
open Catalog

def paragraph1 : List String := ["ובהא", "קמיפלגי", "מר", "סבר", "יש", "העדאה", "ומר", "סבר", "אין", "העדאה"]
def paragraph2 : List String := ["לא", "בחד", "זמנא", "ובפלוגתא", "דסומכוס", "ורבנן", "קמיפלגי", "והא", "משונה", "הוא", "דאית", "ביה", "בזרני"]

def words : List String := paragraph1 ++ paragraph2
abbrev forewarned3275 (master : Bool) : Bool := master

theorem textualCase  :
    ((words.drop 2).take 8 = ["מר", "סבר", "יש", "העדאה", "ומר", "סבר", "אין", "העדאה"]) ∧
    (forewarned3275 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 3 = ["לא", "בחד", "זמנא"]) ∧
    (forewarned3275 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForewarningForPebbles
