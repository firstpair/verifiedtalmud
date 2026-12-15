import VerifiedTalmud.Catalog
/-! 38a:10. The word “even” adds returning the removed pot to leaving it in place. The model lists the operations without specifying the conditions. Rav Sheshet begins a qualification. This paragraph ends before its content, so the attribution is limited to the opening. -/
namespace Talmud.HillelAddsReturningThePot
open Catalog

def words : List String := ["ב\"ה", "אומרים", "אף", "מחזירין:", "אמר", "רב", "ששת", "לדברי", "האומר"]

abbrev operations : List String := ["leave", "return"]
abbrev namedSpeaker : Person := «rav-sheshet»

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 5).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 0).take 4 = ["ב\"ה", "אומרים", "אף", "מחזירין:"]) ∧
    (operations.drop 1 = ["return"] ∧ operations.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 4).take 5 = ["אמר", "רב", "ששת", "לדברי", "האומר"]) ∧
    (namedSpeaker = «rav-sheshet» ∧ operations.head? = some "leave") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HillelAddsReturningThePot
