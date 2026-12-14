import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 19b:6. The second chain is recorded as an alternative and its members are not linked. The teaching is attached to the verse about the leaf that does not wither. -/
namespace Talmud.CasualTalkOfScholars
open Catalog

def words : List String := ["ועלהו", "לא", "יבול", "אמר", "רב", "אחא", "בר", "אדא", "אמר", "רב", "ואמרי", "לה", "אמר", "רב", "אחא", "בר", "אבא", "אמר", "רב", "המנונא", "אמר", "רב", "שאפילו", "שיחת", "חולין", "של", "ת\"ח", "צריכה", "תלמוד", "שנאמר", "(תהלים", "א,", "ג)", "ועלהו", "לא", "יבול"]

abbrev firstChain : List String := ["רב אחא בר אדא", "רב"]
abbrev secondChain : List String := ["רב אחא בר אבא", "רב המנונא", "רב"]
abbrev needsStudy (ofScholar : Bool) := ofScholar

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-adda» then decide ((words.drop 5).take 3 = ["אחא", "בר", "אדא"]) else
  if p = «rav» then decide ((words.drop 8).take 3 = ["אמר", "רב", "ואמרי"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-adda» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 12 = ["ואמרי", "לה", "אמר", "רב", "אחא", "בר", "אבא", "אמר", "רב", "המנונא", "אמר", "רב"]) ∧
    (firstChain.length = 2 ∧ secondChain.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-aha-b-adda» = true ∧
     inPassage «rav» = true ∧
     (words.drop 27).take 2 = ["צריכה", "תלמוד"]) ∧
    (needsStudy s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CasualTalkOfScholars
