import VerifiedTalmud.Catalog
/-! 92a:4–5. A true flag marks one who teaches in this world. Count this world and the World to Come as one each. -/
namespace Talmud.TeachingInBothWorlds
open Catalog

def paragraph4 : List String := ["אמר", "רב", "ששת", "כל", "המלמד", "תורה", "בעוה\"ז", "זוכה", "ומלמדה", "לעולם", "הבא", "שנאמר", "(משלי", "יא,", "כה)", "ומרוה", "גם", "הוא", "יורה"]
def paragraph5 : List String := ["אמר", "רבא", "מניין", "לתחיית", "המתים", "מן", "התורה", "שנאמר", "(דברים", "לג,", "ו)", "יחי", "ראובן", "ואל", "ימות", "יחי", "ראובן", "בעולם", "הזה", "ואל", "ימות", "לעולם", "הבא", "רבינא", "אמר", "מהכא", "(דניאל", "יב,", "ב)", "ורבים", "מישני", "אדמת", "עפר", "יקיצו", "אלה", "לחיי", "עולם", "ואלה", "לחרפות", "לדראון", "עולם", "רב", "אשי", "אמר", "מהכא", "(דניאל", "יב,", "יג)", "ואתה", "לך", "[לקץ]", "ותנוח", "ותעמוד", "לגורלך", "לקץ", "הימין"]

def words : List String := paragraph4 ++ paragraph5
abbrev teachesThere (teachesHere : Bool) := teachesHere

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 1).take 2 = ["רב", "ששת"]) else
  if p = «rava» then decide ((words.drop 20).take 2 = ["רבא", "מניין"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 4 = ["זוכה", "ומלמדה", "לעולם", "הבא"]) ∧
    (teachesThere t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 34).take 8 = ["יחי", "ראובן", "בעולם", "הזה", "ואל", "ימות", "לעולם", "הבא"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TeachingInBothWorlds
