import VerifiedTalmud.Catalog
/-! 30b:2. Use true for payment rather than price and true for dog as the associated category. Matching flags give the two permitted combinations in the baraita. The offspring exception applies independently of the underlying combination. Only the cited grounds for exclusion are considered. -/
namespace Talmud.TwoExcludedCombinationsAndTheirOffspring
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "מנין", "לאתנן", "כלב", "ומחיר", "זונה", "שמותרין", "שנאמר", "ב'", "ולא", "ד'", "ולדותיהן", "מותרין", "שנאמר", "גם", "שניהם", "הם", "ולא", "ולדותיהן"]

abbrev excluded67 (payment dog offspring : Bool) := !offspring && (payment != dog)

theorem textualCase (p d : Bool) :
    ((words.drop 4).take 5 = ["לאתנן", "כלב", "ומחיר", "זונה", "שמותרין"] ∧
     (words.drop 9).take 4 = ["שנאמר", "ב'", "ולא", "ד'"]) ∧
    (excluded67 p d false = false ↔ p = d) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> decide

theorem consequence (p d : Bool) :
    ((words.drop 13).take 8 = ["ולדותיהן", "מותרין", "שנאמר", "גם", "שניהם", "הם", "ולא", "ולדותיהן"]) ∧
    (excluded67 p d true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> decide

end Talmud.TwoExcludedCombinationsAndTheirOffspring
