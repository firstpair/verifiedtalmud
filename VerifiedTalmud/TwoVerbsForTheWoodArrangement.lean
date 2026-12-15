import VerifiedTalmud.Catalog
/-! 26b:8–9. Check the two hypothetical pairs against the words of the objection. Each plural adds vav, changing final kaf to medial kaf where necessary. The first verb comes from the first pair and the second from the second. This is the textual difference invoked for distinct service times. -/
namespace Talmud.TwoVerbsForTheWoodArrangement
open Catalog

def paragraph8 : List String := ["אי", "כתב", "רחמנא", "ובער", "הוה", "אמינא", "חד", "אין", "תרי", "לא", "קמ\"ל", "דנעביד", "חד", "ונעביד", "תרי"]
def paragraph9 : List String := ["א\"כ", "נימא", "קרא", "ובער", "ובערו", "א\"נ", "וערך", "וערכו", "מאי", "ובער", "וערכו", "שמע", "מינה", "כדקא", "אמרינן"]

def words : List String := paragraph8 ++ paragraph9
abbrev pairAt (n : Nat) := (paragraph9[n]!, paragraph9[n+1]!)

theorem textualCase  :
    ((words.drop 11).take 4 = ["דנעביד", "חד", "ונעביד", "תרי"] ∧
     (words.drop 18).take 2 = ["ובער", "ובערו"] ∧
     (words.drop 21).take 2 = ["וערך", "וערכו"]) ∧
    ((pairAt 3).2 = (pairAt 3).1 ++ "ו" ∧ (pairAt 6).1 = "וערך" ∧ (pairAt 6).2 = "וערכו") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 7 = ["מאי", "ובער", "וערכו", "שמע", "מינה", "כדקא", "אמרינן"]) ∧
    (pairAt 9 = ((pairAt 3).1,(pairAt 6).2) ∧ pairAt 9 ≠ pairAt 3 ∧ pairAt 9 ≠ pairAt 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoVerbsForTheWoodArrangement
