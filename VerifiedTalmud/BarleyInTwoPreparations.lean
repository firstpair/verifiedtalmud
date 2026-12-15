import VerifiedTalmud.Catalog
/-! 42b:3–4. The two cases are Median beer and Edomite vinegar. Preserve the ingredient wording. Compare the final ingredient term after removing punctuation. -/
namespace Talmud.BarleyInTwoPreparations
open Catalog

def paragraph3 : List String := ["שכר", "המדי:", "דרמו", "ביה", "מי", "שערי:"]
def paragraph4 : List String := ["וחומץ", "האדומי:", "דשדו", "ביה", "שערי"]

def words : List String := paragraph3 ++ paragraph4
abbrev additive (beer : Bool) := if beer then ["מי", "שערי"] else ["שערי"]

theorem textualCase (beer : Bool) :
    ((words.drop 0).take 6 = ["שכר", "המדי:", "דרמו", "ביה", "מי", "שערי:"] ∧
     (words.drop 6).take 5 = ["וחומץ", "האדומי:", "דשדו", "ביה", "שערי"]) ∧
    (additive beer = ["מי", "שערי"] ↔ beer = true) := by
  refine ⟨by decide, ?_⟩
  cases beer <;> decide

theorem consequence (beer : Bool) :
    ((words.drop 4).take 2 = ["מי", "שערי:"] ∧
     (words.drop 8).take 3 = ["דשדו", "ביה", "שערי"]) ∧
    ((additive beer).getLast? = some "שערי") := by
  refine ⟨by decide, ?_⟩
  cases beer <;> decide

end Talmud.BarleyInTwoPreparations
