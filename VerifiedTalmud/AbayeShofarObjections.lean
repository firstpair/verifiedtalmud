import VerifiedTalmud.Catalog
/-! 26a:14–15. Model Abaye’s apparent multiplicity objection and the designation as a horn as independent sufficient objections in the reply. Test whether the designation as a horn must remain. Compare an apparently single instrument with an apparently multiple one. -/
namespace Talmud.AbayeShofarObjections
open Catalog

def paragraph14 : List String := ["אביי", "אמר", "היינו", "טעמייהו", "דרבנן", "שופר", "אמר", "רחמנא", "ולא", "שנים", "ושלשה", "שופרות", "והא", "דפרה", "כיון", "דקאי", "גילדי", "גילדי", "מיתחזי", "כשנים", "ושלשה", "שופרות"]
def paragraph15 : List String := ["והא", "תנא", "מפני", "שהוא", "קרן", "קאמר", "חדא", "ועוד", "קאמר", "חדא", "דשופר", "אחד", "אמר", "רחמנא", "ולא", "שנים", "ושלשה", "שופרות", "ועוד", "מפני", "שהוא", "קרן"]

def words : List String := paragraph14 ++ paragraph15
abbrev fails (multiple horn : Bool) := multiple || horn

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["אביי"]) else
  false

theorem textualCase (multiple horn : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 5).take 7 = ["שופר", "אמר", "רחמנא", "ולא", "שנים", "ושלשה", "שופרות"] ∧
     (words.drop 40).take 4 = ["ועוד", "מפני", "שהוא", "קרן"]) ∧
    (fails multiple horn ≠ multiple ↔ multiple = false ∧ horn = true) := by
  refine ⟨by decide, ?_⟩
  cases multiple <;> cases horn <;> decide

theorem consequence (h : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 28).take 3 = ["חדא", "ועוד", "קאמר"] ∧
     (words.drop 18).take 4 = ["מיתחזי", "כשנים", "ושלשה", "שופרות"]) ∧
    (fails false h = fails true h ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.AbayeShofarObjections
