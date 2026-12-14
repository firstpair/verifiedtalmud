import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 120a:7–8. The first flag marks an awn standing among other awns, where it serves the stalk; the second asks whether it counts toward the measure. It contracts impurity but does not join. A hair among hairs is treated like an awn among awns: it counts for contracting impurity only when it stands among others, and never toward the measure. -/
namespace Talmud.AwnAmongAwns
open Catalog

def paragraph7 : List String := ["נימא", "אחת", "למאי", "חזיא", "כדאמר", "רבי", "אילעא", "במלאי", "שבין", "המלאין", "ה\"נ", "בנימא", "שבין", "הנימין"]
def paragraph8 : List String := ["והיכא", "איתמר", "דרבי", "אילעא", "אהא", "דתנן", "המלאי", "שבשבלין", "מטמאין", "ומיטמאין", "ואין", "מצטרפין", "מלאי", "למאי", "חזיא", "אמר", "רבי", "אילעא", "במלאי", "שבין", "המלאין:"]

def words : List String := paragraph7 ++ paragraph8
abbrev contracts (amongOthers forMeasure : Bool) : Bool := amongOthers && !forMeasure

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ilaa» then decide ((words.drop 5).take 2 = ["רבי", "אילעא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ilaa» = true ∧
     (words.drop 32).take 3 = ["במלאי", "שבין", "המלאין:"]) ∧
    (contracts true false = true ∧ contracts true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-ilaa» = true ∧
     (words.drop 11).take 3 = ["בנימא", "שבין", "הנימין"]) ∧
    (contracts a b = true ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AwnAmongAwns
