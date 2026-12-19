import VerifiedTalmud.Catalog
/-! 91b:1–2. Sacrifice. Two verses. -/
namespace Talmud.TwoVersesForGuiltAndSin
open Catalog

def paragraph1 : List String := ["דאמר", "מר", "חטאת", "ואשם", "מנין", "תלמוד", "לומר", "זבח"]
def paragraph2 : List String := ["הני", "מילי", "היכא", "דתרוייהו", "כי", "הדדי", "נינהו", "אבל", "היכא", "דאשם", "להכשיר", "וחטאת", "לכפר", "בעינן", "תרי", "קראי"]

def words : List String := paragraph1 ++ paragraph2
abbrev verses4773 : Nat := 2

theorem textualCase  :
    ((words.drop 2).take 6 = ["חטאת", "ואשם", "מנין", "תלמוד", "לומר", "זבח"]) ∧
    (verses4773 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 3 = ["בעינן", "תרי", "קראי"]) ∧
    (verses4773 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoVersesForGuiltAndSin
