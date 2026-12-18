import VerifiedTalmud.Catalog
/-! 59a:1. Size in split beans. The Gemara asks. -/
namespace Talmud.SplitBeanDrops
open Catalog

def words : List String := ["היו", "עליה", "טיפי", "דמים", "למטה", "וטיפי", "דמים", "למעלה", "תולה", "בעליון", "עד", "כגריס", "מאי", "לאו", "כגריס", "מלמטה", "לא", "כגריס", "מלמעלה"]

abbrev attributes3361 (size : Nat) : Bool := size ≤ 1

theorem textualCase  :
    ((words.drop 0).take 12 = ["היו", "עליה", "טיפי", "דמים", "למטה", "וטיפי", "דמים", "למעלה", "תולה", "בעליון", "עד", "כגריס"]) ∧
    (attributes3361 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 4 = ["מאי", "לאו", "כגריס", "מלמטה"]) ∧
    (attributes3361 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SplitBeanDrops
