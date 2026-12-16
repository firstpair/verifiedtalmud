import VerifiedTalmud.Catalog
/-! 142b:8. The future sons do not yet exist. The second component concerns the attempted gift alone and leaves later inheritance intact. The two possible treatments agree on the future sons while differing on the older son’s additional share. The dispute follows. -/
namespace Talmud.TheOlderSonAndTheProspectiveGift
open Catalog

def words : List String := ["ההוא", "דאמר", "לדביתהו", "נכסי", "לבני", "דיהוו", "לי", "מיניך", "אתא", "בריה", "קשישא", "אמר", "ליה", "ההוא", "גברא", "מאי", "תיהוי", "עליה", "אמר", "ליה", "זיל", "קני", "כחד", "מברא", "הנך", "ודאי", "לא", "קנו", "דאכתי", "ליתנהו"]

abbrev gifts538 (olderExtra : Bool) := (olderExtra,false)

theorem textualCase (o : Bool) :
    ((words.drop 3).take 5 = ["נכסי", "לבני", "דיהוו", "לי", "מיניך"] ∧
     (words.drop 24).take 6 = ["הנך", "ודאי", "לא", "קנו", "דאכתי", "ליתנהו"]) ∧
    ((gifts538 o).2 = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    ((words.drop 20).take 4 = ["זיל", "קני", "כחד", "מברא"] ∧
     (words.drop 24).take 4 = ["הנך", "ודאי", "לא", "קנו"]) ∧
    ((gifts538 true).2 = (gifts538 false).2 ∧ (gifts538 true).1 ≠ (gifts538 false).1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheOlderSonAndTheProspectiveGift
