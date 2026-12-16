import VerifiedTalmud.Catalog
/-! 26a:10. With the father’s standing established, either rumor about the mother is sufficient for the described interim step. The flags record reports rather than findings. Record the earlier suspension and the number of witnesses affirming priesthood. The later adjudication lies beyond this paragraph. -/
namespace Talmud.AChallengeToPresumedPriesthood
open Catalog

def words : List String := ["אלא", "הכא", "במאי", "עסקינן", "דמוחזק", "לן", "באבוה", "דהאי", "דכהן", "הוא", "ונפק", "עליה", "קלא", "דבן", "גרושה", "או", "בן", "חלוצה", "הוא", "ואחתיניה", "ואתא", "עד", "אחד", "ואמר", "ידענא", "ביה", "דכהן", "הוא"]

abbrev suspended642 (father divorce halitza : Bool) := father && (divorce || halitza)
abbrev record642 (f d h : Bool) := (suspended642 f d h,1)

theorem textualCase (d h : Bool) :
    ((words.drop 4).take 16 = ["דמוחזק", "לן", "באבוה", "דהאי", "דכהן", "הוא", "ונפק", "עליה", "קלא", "דבן", "גרושה", "או", "בן", "חלוצה", "הוא", "ואחתיניה"]) ∧
    (suspended642 true d h = true ↔ d = true ∨ h = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases h <;> decide

theorem consequence (d h : Bool) :
    ((words.drop 20).take 8 = ["ואתא", "עד", "אחד", "ואמר", "ידענא", "ביה", "דכהן", "הוא"]) ∧
    (record642 true d h = (true,1) ↔ d = true ∨ h = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases h <;> decide

end Talmud.AChallengeToPresumedPriesthood
