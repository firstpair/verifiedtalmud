import VerifiedTalmud.Catalog
/-! 15a:9. Fix a creditor with a claim. Model the proposed reach of Rabbi Natan’s general rule to the severance gift absent a specific exclusion. Rejecting the general collection mechanism blocks this route regardless of the additional reading. -/
namespace Talmud.TheExclusionOfTheServantsCreditor
open Catalog

def words : List String := ["אתא", "לו", "לאפוקי", "ואידך", "בעלמא", "נמי", "לא", "סבירא", "לן", "כרבי", "נתן"]

abbrev redirected (natan excluded : Bool) := natan && !excluded

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 9).take 2 = ["כרבי", "נתן"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 0).take 3 = ["אתא", "לו", "לאפוקי"]) ∧
    (redirected n false ≠ redirected n true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 3).take 8 = ["ואידך", "בעלמא", "נמי", "לא", "סבירא", "לן", "כרבי", "נתן"]) ∧
    (redirected false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheExclusionOfTheServantsCreditor
