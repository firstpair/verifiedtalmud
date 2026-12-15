import VerifiedTalmud.Catalog
/-! 112b:9–10. Model only the rejected ground for prohibition. Another spout can be used without undoing the first knot. The second means of access differs physically. Both passages reject inferring permanence on this ground alone. -/
namespace Talmud.TwoSpoutsAndAPotCover
open Catalog

def paragraph9 : List String := ["ונודות", "יין", "ושמן:", "פשיטא", "לא", "צריכא", "דאית", "ליה", "תרתי", "אוני", "מהו", "דתימא", "חדא", "מינייהו", "בטולי", "מבטל", "לה", "קמ\"ל:"]
def paragraph10 : List String := ["קדירה", "של", "בשר:", "פשיטא", "לא", "צריכא", "דאית", "לה", "שלאכא", "מהו", "דתימא", "בטולי", "מבטל", "לה", "קמ\"ל:"]

def words : List String := paragraph9 ++ paragraph10
inductive Vessel where | jug | pot deriving DecidableEq
abbrev alternate : Vessel → Bool | .jug => true | .pot => true
abbrev excluded (inferPermanence : Bool) (v : Vessel) := inferPermanence && alternate v

theorem textualCase  :
    ((words.drop 6).take 4 = ["דאית", "ליה", "תרתי", "אוני"] ∧
     (words.drop 12).take 6 = ["חדא", "מינייהו", "בטולי", "מבטל", "לה", "קמ\"ל:"]) ∧
    (excluded true .jug = true ∧ excluded false .jug = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    ((words.drop 24).take 9 = ["דאית", "לה", "שלאכא", "מהו", "דתימא", "בטולי", "מבטל", "לה", "קמ\"ל:"]) ∧
    (excluded b .pot = excluded b .jug) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TwoSpoutsAndAPotCover
