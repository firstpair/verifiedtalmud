import VerifiedTalmud.Catalog
/-! 5b:1. The flag says whether it alludes to his wisdom. “Say to wisdom: You are my sister.” -/
namespace Talmud.SistersSonForWisdom
open Catalog

def words : List String := ["על", "שם", "חכמתו", "דכתיב", "(משלי", "ז,", "ד)", "אמור", "לחכמה", "אחותי", "את"]

abbrev reason2774 (wisdom : Bool) : Bool := wisdom

theorem textualCase  :
    ((words.drop 0).take 3 = ["על", "שם", "חכמתו"]) ∧
    (reason2774 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 4 = ["אמור", "לחכמה", "אחותי", "את"]) ∧
    (reason2774 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SistersSonForWisdom
