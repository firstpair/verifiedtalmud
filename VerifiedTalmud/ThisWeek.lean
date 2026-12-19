import VerifiedTalmud.Catalog
/-! 60b:4. Whole week. No. -/
namespace Talmud.ThisWeek
open Catalog

def words : List String := ["שבת", "זו", "אסור", "בכל", "השבת", "כולה:", "פשיטא", "מהו", "דתימא", "יומי", "דשבתא", "קאמר", "קמ\"ל:"]

abbrev wholeWeek4398 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["שבת", "זו", "אסור", "בכל", "השבת", "כולה:"]) ∧
    (wholeWeek4398 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 5 = ["מהו", "דתימא", "יומי", "דשבתא", "קאמר"]) ∧
    (wholeWeek4398 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThisWeek
