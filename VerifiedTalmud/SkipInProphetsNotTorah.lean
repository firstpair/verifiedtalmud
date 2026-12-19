import VerifiedTalmud.Catalog
/-! 24a:5. Prophets only. He skips. -/
namespace Talmud.SkipInProphetsNotTorah
open Catalog

def words : List String := ["מדלגין", "בנביא", "ואין", "מדלגין", "בתורה:", "ורמינהי", "קורא", "(ויקרא", "טז,", "א)", "אחרי", "מות", "(ויקרא", "כג,", "כז)", "ואך", "בעשור", "והא", "קא", "מדלג"]

abbrev skipTorah5556 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 5 = ["מדלגין", "בנביא", "ואין", "מדלגין", "בתורה:"]) ∧
    (skipTorah5556 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 3 = ["והא", "קא", "מדלג"]) ∧
    (skipTorah5556 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SkipInProphetsNotTorah
