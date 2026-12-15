import VerifiedTalmud.Catalog
/-! 14a:20. Compare the written noun and its interpretive replacement while preserving the following comparison. Compare the five tokens after the negative and affirmative descriptions of fashioning a form. -/
namespace Talmud.RockAndArtistInHannahsVerse
open Catalog

def words : List String := ["(שמואל", "א", "ב,", "ב)", "ואין", "צור", "כאלהינו", "אין", "צייר", "כאלהינו", "אדם", "צר", "צורה", "על", "גבי", "הכותל", "ואינו", "יכול", "להטיל", "בה", "רוח", "ונשמה", "קרבים", "ובני", "מעים", "אבל", "הקב\"ה", "צר", "צורה", "בתוך", "צורה", "ומטיל", "בה", "רוח", "ונשמה", "קרבים", "ובני", "מעים"]

abbrev citation := (words.drop 5).take 2
abbrev exposition := (words.drop 8).take 2
abbrev firstList := (words.drop 20).take 5
abbrev secondList := words.drop 33

theorem textualCase  :
    ((words.drop 4).take 6 = ["ואין", "צור", "כאלהינו", "אין", "צייר", "כאלהינו"]) ∧
    (citation.head? = some "צור" ∧ exposition.head? = some "צייר" ∧ citation.tail = exposition.tail) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 9 = ["ואינו", "יכול", "להטיל", "בה", "רוח", "ונשמה", "קרבים", "ובני", "מעים"] ∧
     (words.drop 31).take 7 = ["ומטיל", "בה", "רוח", "ונשמה", "קרבים", "ובני", "מעים"]) ∧
    (firstList.length = 5 ∧ firstList = secondList) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RockAndArtistInHannahsVerse
