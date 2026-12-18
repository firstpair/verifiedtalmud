import VerifiedTalmud.Catalog
/-! 133b:3. The flag says whether he was embarrassed. “I will hasten it in its time.” -/
namespace Talmud.IWillHastenItInItsTime
open Catalog

def words : List String := ["אכסיף", "קרי", "עליה", "(ישעיהו", "ס,", "כב)", "אני", "ה'", "בעתה", "אחישנה:"]

abbrev comforted3314 (embarrassed : Bool) : Bool := embarrassed

theorem textualCase  :
    ((words.drop 0).take 1 = ["אכסיף"]) ∧
    (comforted3314 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["אני", "ה'", "בעתה", "אחישנה:"]) ∧
    (comforted3314 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IWillHastenItInItsTime
