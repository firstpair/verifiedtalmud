import VerifiedTalmud.Catalog
/-! 25a:6–7. Use true for an obligation to proclaim and hold the absence of produce inside fixed. The rim would have retained some fruit. Compare the explanations only on the shared case of an empty basket facing the fruit. -/
namespace Talmud.OrientationAndTheEmptyBasketRim
open Catalog

def paragraph6 : List String := ["ואיבעית", "אימא", "הא", "והא", "דלא", "אשתייר", "בה", "מידי", "ולא", "קשיא", "הא", "דמהדרי", "אפיה", "לגבי", "פירי", "הא", "דלא", "מהדרי", "אפיה", "לגבי", "פירי"]
def paragraph7 : List String := ["ואיבעית", "אימא", "הא", "והא", "דמהדרי", "אפיה", "לגבי", "פירי", "ולא", "קשיא", "הא", "דאית", "לה", "אוגנין", "לצנא", "הא", "דלית", "לה", "אוגנין", "לצנא:"]

def words : List String := paragraph6 ++ paragraph7
abbrev byDirection (faces : Bool) := faces
abbrev byRim (hasRim : Bool) := !hasRim

theorem textualCase (f : Bool) :
    ((words.drop 4).take 4 = ["דלא", "אשתייר", "בה", "מידי"] ∧
     (words.drop 10).take 11 = ["הא", "דמהדרי", "אפיה", "לגבי", "פירי", "הא", "דלא", "מהדרי", "אפיה", "לגבי", "פירי"]) ∧
    (byDirection f = false ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (r : Bool) :
    ((words.drop 23).take 6 = ["הא", "והא", "דמהדרי", "אפיה", "לגבי", "פירי"] ∧
     (words.drop 31).take 10 = ["הא", "דאית", "לה", "אוגנין", "לצנא", "הא", "דלית", "לה", "אוגנין", "לצנא:"]) ∧
    (byDirection true ≠ byRim r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.OrientationAndTheEmptyBasketRim
