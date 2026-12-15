import VerifiedTalmud.Catalog
/-! 67b:7. Check both pairs of words for the hen and wine and the expression for thirteen years directly. Check that the final two words invite the guest to rise and eat. -/
namespace Talmud.TheUnexpectedMealAtRavasHouse
open Catalog

def words : List String := ["אדהכי", "אתאי", "אחתיה", "דרבא", "דלא", "חזיא", "ליה", "תליסרי", "שני", "ואתיא", "ליה", "תרנגולת", "פטומה", "ויין", "ישן", "אמר", "מאי", "דקמא", "א\"ל", "נענתי", "לך", "קום", "אכול"]

abbrev years := (words.drop 7).take 2
abbrev provisions := (words.drop 11).take 4
abbrev invitation := words.drop 21

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 2 = ["אחתיה", "דרבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 4).take 5 = ["דלא", "חזיא", "ליה", "תליסרי", "שני"] ∧
     (words.drop 9).take 6 = ["ואתיא", "ליה", "תרנגולת", "פטומה", "ויין", "ישן"]) ∧
    (provisions = ["תרנגולת","פטומה","ויין","ישן"] ∧ years = ["תליסרי","שני"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 19).take 4 = ["נענתי", "לך", "קום", "אכול"]) ∧
    (invitation = ["קום","אכול"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheUnexpectedMealAtRavasHouse
