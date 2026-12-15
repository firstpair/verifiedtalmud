import VerifiedTalmud.Catalog
/-! 22a:4. A vow creates the status and an offering follows. The reply also requires that the offering be for the speech itself. The offering restores permission to drink wine. Without the direct connection to speech the example fails the test even if speech created the status. -/
namespace Talmud.NaziriteOfferingAndThePurposeOfSpeech
open Catalog

def words : List String := ["והרי", "נזיר", "מביא", "קרבנו", "על", "דבורו", "קאמרינן", "והאי", "מביא", "קרבן", "לאשתרויי", "ליה", "חמרא", "הוא", "דקא", "מייתי"]

abbrev qualifies (speechCreatedStatus offeredForSpeech : Bool) := speechCreatedStatus && offeredForSpeech

theorem textualCase  :
    ((words.drop 0).take 2 = ["והרי", "נזיר"] ∧
     (words.drop 2).take 5 = ["מביא", "קרבנו", "על", "דבורו", "קאמרינן"]) ∧
    (qualifies true true = true ∧ qualifies true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 10).take 6 = ["לאשתרויי", "ליה", "חמרא", "הוא", "דקא", "מייתי"]) ∧
    (qualifies s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NaziriteOfferingAndThePurposeOfSpeech
