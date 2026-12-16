import VerifiedTalmud.Catalog
/-! 24a:22. If extended to tefillin, the scroll rule would require resting them on a surface. Declining the analogy removes this particular requirement for tefillin. -/
namespace Talmud.PlacementLikeAScroll
open Catalog

def words : List String := ["אי", "הכי", "מאי", "למימרא", "מהו", "דתימא", "תיבעי", "הנחה", "כספר", "תורה", "קמ\"ל:"]

abbrev needs545 (scroll analogy : Bool) := scroll || analogy

theorem textualCase  :
    ((words.drop 4).take 6 = ["מהו", "דתימא", "תיבעי", "הנחה", "כספר", "תורה"]) ∧
    (needs545 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 10).take 1 = ["קמ\"ל:"]) ∧
    (needs545 s false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PlacementLikeAScroll
