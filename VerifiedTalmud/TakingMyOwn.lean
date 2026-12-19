import VerifiedTalmud.Catalog
/-! 28a:3. Should say say. Difficulty. -/
namespace Talmud.TakingMyOwn
open Catalog

def words : List String := ["אי", "הכי", "ואמור", "לו", "ואומרים", "לו", "מיבעי", "ליה", "שלי", "אני", "נוטל", "שלו", "הוא", "נוטל", "מיבעי", "ליה", "קשיא"]

abbrev difficulty3938 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 8 = ["אי", "הכי", "ואמור", "לו", "ואומרים", "לו", "מיבעי", "ליה"]) ∧
    (difficulty3938 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 9 = ["שלי", "אני", "נוטל", "שלו", "הוא", "נוטל", "מיבעי", "ליה", "קשיא"]) ∧
    (difficulty3938 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TakingMyOwn
