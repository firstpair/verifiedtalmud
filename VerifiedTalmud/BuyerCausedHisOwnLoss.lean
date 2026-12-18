import VerifiedTalmud.Catalog
/-! 23b:7. The flag says whether the party is the buyer. He caused his own loss. -/
namespace Talmud.BuyerCausedHisOwnLoss
open Catalog

def words : List String := ["אלא", "לוקח", "מכדי", "מידע", "ידע", "דכל", "חד", "וחד", "איכא", "עליה", "כתובה", "אמאי", "ניזיל", "וניזבון", "איהו", "הוא", "דאפסיד", "אנפשיה:"]

abbrev protected3310 (buyer : Bool) : Bool := !buyer

theorem textualCase  :
    ((words.drop 0).take 5 = ["אלא", "לוקח", "מכדי", "מידע", "ידע"]) ∧
    (protected3310 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 4 = ["איהו", "הוא", "דאפסיד", "אנפשיה:"]) ∧
    (protected3310 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BuyerCausedHisOwnLoss
