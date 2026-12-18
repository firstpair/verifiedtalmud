import VerifiedTalmud.Catalog
/-! 29a:8. The question concerns eating the designated and worshipped animals. Rav Pappa answers in 29a:9. Hold other conditions fixed and require ordinary permission before an offering can qualify. Apply Rav Pappa’s reasoning from the next paragraph to each class separately. The premise rules out redundant exclusions. -/
namespace Talmud.WhyAskAboutOrdinaryConsumption
open Catalog

def words : List String := ["איזהו", "נעבד", "כו'", "מנא", "הני", "מילי"]

def context29ap9 : List String := ["אמר", "רב", "פפא", "דאמר", "קרא", "(יחזקאל", "מה,", "טו)", "ממשקה", "ישראל", "מן", "המותר", "לישראל", "ואי", "ס\"ד", "אסירי", "להדיוט", "למה", "לי", "קרא", "ממעטינהו", "מגבוה"]
abbrev eligible1751 (edible excluded : Bool) := edible && !excluded
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context29ap9.drop 1).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 3 = ["איזהו", "נעבד", "כו'"] ∧
     (words.drop 3).take 3 = ["מנא", "הני", "מילי"]) ∧
    (eligible1751 e false ≠ eligible1751 e true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (d w : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 3).take 3 = ["מנא", "הני", "מילי"]) ∧
    ((eligible1751 d false ≠ eligible1751 d true ∧ eligible1751 w false ≠ eligible1751 w true) ↔ d = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases w <;> decide

end Talmud.WhyAskAboutOrdinaryConsumption
