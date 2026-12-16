import VerifiedTalmud.Catalog
/-! 39b:19. The definition requires recognition of both head and spine. The line names one or two kilbit fish. Allocation of the counts to particular circumstances is left to the continuation. -/
namespace Talmud.TheHeadSpineAndBrineTests
open Catalog

def words : List String := ["וטרית", "שאינה", "טרופה:", "תנו", "רבנן", "איזו", "היא", "טרית", "שאינה", "טרופה", "כל", "שראש", "ושדרה", "ניכר", "ואיזו", "ציר", "שיש", "בה", "דגה", "כל", "שכילבית", "אחת", "או", "שתי", "כילביות"]

abbrev intact523 (head spine : Bool) := head && spine
abbrev counts523 := [1,2]

theorem textualCase (h s : Bool) :
    ((words.drop 5).take 9 = ["איזו", "היא", "טרית", "שאינה", "טרופה", "כל", "שראש", "ושדרה", "ניכר"]) ∧
    (intact523 h s = true ↔ h = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

theorem consequence  :
    ((words.drop 14).take 11 = ["ואיזו", "ציר", "שיש", "בה", "דגה", "כל", "שכילבית", "אחת", "או", "שתי", "כילביות"]) ∧
    (1 ∈ counts523 ∧ 2 ∈ counts523 ∧ 0 ∉ counts523) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheHeadSpineAndBrineTests
