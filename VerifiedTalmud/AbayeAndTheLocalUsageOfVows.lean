import VerifiedTalmud.Catalog
/-! 19b:10–11. In Judah the two unqualified terms have opposite outcomes. No constant verdict for that region can account for both. The model concerns the two reported terms alone. Compare a rule keyed to Galilee alone with one keyed to unfamiliarity with priestly dedications. For unqualified dedications the predictions diverge exactly for informed Galileans or uninformed Judeans. -/
namespace Talmud.AbayeAndTheLocalUsageOfVows
open Catalog

def paragraph10 : List String := ["אימא", "סיפא", "סתם", "חרמים", "ביהודה", "מותרין", "ובגליל", "אסורין", "שאין", "אנשי", "הגליל", "מכירין", "את", "חרמי", "הכהנים", "הא", "מכירין", "מותרין", "אלמא", "ספיקא", "לקולא"]
def paragraph11 : List String := ["אמר", "אביי", "סיפא", "רבי", "אלעזר", "ברבי", "צדוק", "היא", "דתניא", "רבי", "יהודה", "אומר", "סתם", "תרומה", "ביהודה", "אסורה", "רבי", "אלעזר", "ברבי", "צדוק", "אומר", "סתם", "חרמים", "בגליל", "אסורין"]

def words : List String := paragraph10 ++ paragraph11
def strict (galilee dedication : Bool) := galilee == dedication

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 22).take 1 = ["אביי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 30).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 6 = ["סתם", "חרמים", "ביהודה", "מותרין", "ובגליל", "אסורין"] ∧
     (words.drop 33).take 4 = ["סתם", "תרומה", "ביהודה", "אסורה"]) ∧
    (¬ (v = strict false true ∧ v = strict false false)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (g known : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 7 = ["שאין", "אנשי", "הגליל", "מכירין", "את", "חרמי", "הכהנים"] ∧
     (words.drop 15).take 3 = ["הא", "מכירין", "מותרין"] ∧
     (words.drop 42).take 4 = ["סתם", "חרמים", "בגליל", "אסורין"]) ∧
    (strict g true ≠ (!known) ↔ g = known) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases known <;> decide

end Talmud.AbayeAndTheLocalUsageOfVows
