import VerifiedTalmud.Catalog
/-! 22a:2. The flag says whether he dedicated them. From that moment, for charity. -/
namespace Talmud.RugsForRansom
open Catalog

def words : List String := ["אמרו", "ליה", "במטותא", "מינך", "במאי", "חשדתינן", "א\"ל", "אמינא", "פדיון", "שבויים", "איקלע", "להו", "לרבנן", "ואכסיפו", "למימר", "לי", "אמרו", "ליה", "השתא", "נשקלינהו", "מר", "אמר", "להו", "מההוא", "שעתא", "אסחתינהו", "מדעתאי", "לצדקה"]

abbrev charity3303 (dedicated : Bool) : Bool := dedicated

theorem textualCase  :
    ((words.drop 7).take 6 = ["אמינא", "פדיון", "שבויים", "איקלע", "להו", "לרבנן"]) ∧
    (charity3303 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 5 = ["מההוא", "שעתא", "אסחתינהו", "מדעתאי", "לצדקה"]) ∧
    (charity3303 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RugsForRansom
