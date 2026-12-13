import VerifiedTalmud.Catalog
import VerifiedTalmud.NestReasons
/-! 25a:4–6. Align the two texts by the shared first thirteen tokens of the reasons. Expand the divine title and normalize the final word only in this comparison. -/
namespace Talmud.ParallelNest
open Catalog

def parallelText : List String := ["חד", "אמר", "מפני", "שמטיל", "קנאה", "במעשה", "בראשית", "וחד", "אמר", "מפני", "שעושה", "מדותיו", "של", "הקב\"ה", "רחמים", "ואינן", "אלא", "גזירות"]

open NestReasons
theorem sharedStart : parallelText.take 13 = original.take 13 ∧ parallelText ≠ original := by decide

theorem alignment :
    parallelText.take 13 ++ ["הקדוש","ברוך","הוא"] ++ (parallelText.drop 14).take 3 ++ ["גזרות"] = original := by decide

def report (first second : Person) :=
  (first = «rebbi-yose-b-rebbu-abun» ∨ first = «rabbi-yose-b-zevida») ∧ (second = «rebbi-yose-b-rebbu-abun» ∨ second = «rabbi-yose-b-zevida») ∧ first ≠ second

theorem samePossibilities (a b : Person) : report a b ↔ assigns a b := by
  have h : «rebbi-yose-b-rebbu-abun» ≠ «rabbi-yose-b-zevida» := by decide
  unfold report assigns
  grind

theorem noReversal (p : Person) (e : Prop) (h : defense «rabbah-b-nachmani» p e) :
    p = «abaye» ∧ ¬ defense p «rabbah-b-nachmani» e := by
  exact ⟨h.2.1, fun g => (show «abaye» ≠ «rabbah-b-nachmani» by decide) (h.2.1.symm.trans g.1)⟩

end Talmud.ParallelNest
