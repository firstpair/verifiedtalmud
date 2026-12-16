import VerifiedTalmud.Catalog
/-! 55b:8. Membership in the list denotes reference to the same organ in the teaching. The final word includes the source punctuation. The identification is local to this passage. -/
namespace Talmud.ThreeTermsForTheWomb
open Catalog

def words : List String := ["ניטלה", "האם", "שלה:", "תנא", "היא", "האם", "היא", "טרפחת", "והיא", "שלפוחית:"]

abbrev terms580 := [words[5]!, words[7]!, words[9]!]
abbrev denotes580 (term : String) := term ∈ terms580

theorem textualCase  :
    ((words.drop 4).take 4 = ["היא", "האם", "היא", "טרפחת"]) ∧
    (denotes580 "האם" ∧ denotes580 "טרפחת") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 2 = ["והיא", "שלפוחית:"]) ∧
    (denotes580 "שלפוחית:" ∧ terms580.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeTermsForTheWomb
