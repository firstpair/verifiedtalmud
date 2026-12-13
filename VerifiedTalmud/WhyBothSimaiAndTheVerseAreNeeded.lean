import VerifiedTalmud.Catalog
/-! 8a:15. Represent the count and the exclusion of the rival reading as separate constraints. The verse alone allows both count choices exactly when its reading is respected. A permitted alternative to the joint answer exists exactly when at least one of the two independent constraints is omitted. -/
namespace Talmud.WhyBothSimaiAndTheVerseAreNeeded
open Catalog

def words : List String := ["ואיצטריך", "דרבי", "סימאי", "ואיצטריך", "מזובו", "דאי", "מדרבי", "סימאי", "הוה", "אמינא", "כי", "קושיין", "קמשמע", "לן", "מזובו", "ואי", "מזובו", "לא", "ידענא", "כמה", "ראיות", "קמשמע", "לן", "דרבי", "סימאי"]

def fits (count source reading number : Bool) := (!count || number) && (!source || reading)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-simai» then decide ((words.drop 1).take 2 = ["דרבי", "סימאי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rebbi-simai» = true ∧
     (words.drop 15).take 10 = ["ואי", "מזובו", "לא", "ידענא", "כמה", "ראיות", "קמשמע", "לן", "דרבי", "סימאי"]) ∧
    ((fits false true r true && fits false true r false) = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c s : Bool) :
    (inPassage «rebbi-simai» = true ∧
     (words.drop 0).take 5 = ["ואיצטריך", "דרבי", "סימאי", "ואיצטריך", "מזובו"] ∧
     (words.drop 5).take 7 = ["דאי", "מדרבי", "סימאי", "הוה", "אמינא", "כי", "קושיין"]) ∧
    ((fits c s false true || fits c s true false) = true ↔ c = false ∨ s = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

end Talmud.WhyBothSimaiAndTheVerseAreNeeded
