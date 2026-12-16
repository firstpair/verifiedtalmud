import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 3a:16. The objection allows a different count in the first verse. Take true to mean the reign of Artaxerxes and fix the second identification. The continuation on 3b links the two twentieth years. Assuming that link, the explicit second identification transfers to the first. -/
namespace Talmud.TheUnspecifiedTwentiethYear
open Catalog

def words : List String := ["בשלמא", "היאך", "מפרש", "דלארתחשסתא", "אלא", "האי", "ממאי", "דלארתחשסתא", "דילמא"]

abbrev matched210 (first second : Bool) := first = second

def inPassage (p : Person) : Bool :=
  if p = «artaxerxes» then decide ((words.drop 3).take 1 = ["דלארתחשסתא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «artaxerxes» = true ∧
     (words.drop 0).take 4 = ["בשלמא", "היאך", "מפרש", "דלארתחשסתא"] ∧
     (words.drop 4).take 4 = ["אלא", "האי", "ממאי", "דלארתחשסתא"]) ∧
    ((matched210 f true ↔ f = true) ∧ ¬ matched210 false true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f s : Bool) :
    (inPassage «artaxerxes» = true ∧
     (words.drop 6).take 3 = ["ממאי", "דלארתחשסתא", "דילמא"]) ∧
    (matched210 f s → s = true → f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

end Talmud.TheUnspecifiedTwentiethYear
