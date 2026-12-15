import VerifiedTalmud.Catalog
/-! 36a:10. The first flag says she is grown, the second that the claim concerns the first night. Rav gives her the first night; otherwise a grown woman has no claim against her. The function gives who grants the grown woman the first night: Rav. -/
namespace Talmud.RavGivesTheGrownWomanTheFirstNight
open Catalog

def words : List String := ["והבוגרת", "אין", "לה", "טענת", "בתולים:", "והאמר", "רב", "בוגרת", "נותנין", "לה", "לילה", "הראשון"]

abbrev hasClaim (grown firstNight : Bool) : Bool := !grown || firstNight
abbrev grants (grown : Bool) : Option Person := if grown then some «rav» else none

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 1 = ["רב"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 7).take 5 = ["בוגרת", "נותנין", "לה", "לילה", "הראשון"]) ∧
    (hasClaim true f = f ∧ hasClaim false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 5).take 2 = ["והאמר", "רב"]) ∧
    (grants true = some «rav» ∧ grants false = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavGivesTheGrownWomanTheFirstNight
