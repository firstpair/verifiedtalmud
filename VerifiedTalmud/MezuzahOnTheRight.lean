import VerifiedTalmud.Catalog
/-! 11b:8–9. The Gemara rejects the limitation, since all need life. The flag marks a male. The side follows the foot with which one who enters steps first. A true result marks the right side for one entering. -/
namespace Talmud.MezuzahOnTheRight
open Catalog

def paragraph8 : List String := ["ואימא", "הכי", "נמי", "אמר", "קרא", "(דברים", "יא,", "כא)", "למען", "ירבו", "ימיכם", "וימי", "בניכם", "הני", "בעו", "חיי", "והני", "לא", "בעו", "חיי"]
def paragraph9 : List String := ["אלא", "ביתך", "למה", "לי", "כדרבא", "דאמר", "רבא", "דרך", "ביאתך", "וכי", "עקר", "איניש", "כרעיה", "דימינא", "עקר", "ברישא"]

def words : List String := paragraph8 ++ paragraph9
abbrev needsLife (male : Bool) := true
abbrev mezuzahDuty (male : Bool) := needsLife male
abbrev onRight (entering rightFootFirst : Bool) := entering == rightFootFirst

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 24).take 1 = ["כדרבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 7 = ["הני", "בעו", "חיי", "והני", "לא", "בעו", "חיי"]) ∧
    (mezuzahDuty m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 27).take 9 = ["דרך", "ביאתך", "וכי", "עקר", "איניש", "כרעיה", "דימינא", "עקר", "ברישא"]) ∧
    (onRight true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MezuzahOnTheRight
