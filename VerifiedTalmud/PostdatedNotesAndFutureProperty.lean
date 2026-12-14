import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 157b:2–3. The second flag marks a note dated before the loan. He quotes it in the name of Ravina, who is not linked because the name has two bearers. If such property were not liened, a postdated note would wrongly seize what the borrower acquired between the writing and the stated date. -/
namespace Talmud.PostdatedNotesAndFutureProperty
open Catalog

def paragraph2 : List String := ["אמר", "רב", "יעקב", "מנהר", "פקוד", "משמיה", "דרבינא", "תא", "שמע", "שטרי", "חוב", "המוקדמין", "פסולין", "והמאוחרין", "כשרין"]
def paragraph3 : List String := ["ואי", "סלקא", "דעתך", "דאיקני", "קנה", "ומכר", "דאיקני", "קנה", "והוריש", "לא", "משתעבד", "מאוחרין", "אמאי", "כשרין", "דאיקני", "הוא"]

def words : List String := paragraph2 ++ paragraph3
abbrev noteValid (witnessed antedated : Bool) := witnessed && !antedated
abbrev postdatedSafe (futurePropertyLiened acquiredBetween : Bool) := futurePropertyLiened || !acquiredBetween

def inPassage (p : Person) : Bool :=
  if p = «rav-yaakov-of-nehar-pekod» then decide ((words.drop 2).take 3 = ["יעקב", "מנהר", "פקוד"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-yaakov-of-nehar-pekod» = true ∧
     (words.drop 9).take 6 = ["שטרי", "חוב", "המוקדמין", "פסולין", "והמאוחרין", "כשרין"]) ∧
    (noteValid true a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-yaakov-of-nehar-pekod» = true ∧
     (words.drop 26).take 3 = ["מאוחרין", "אמאי", "כשרין"]) ∧
    (postdatedSafe false a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.PostdatedNotesAndFutureProperty
