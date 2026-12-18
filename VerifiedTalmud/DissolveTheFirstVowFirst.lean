import VerifiedTalmud.Catalog
/-! 90a:4. The flag says whether a vow must take effect before being dissolved. Either order would do. -/
namespace Talmud.DissolveTheFirstVowFirst
open Catalog

def words : List String := ["לימא", "מסייע", "ליה", "קונם", "שאיני", "נהנה", "לפלוני", "ולמי", "שאשאל", "עליו", "נשאל", "על", "הראשון", "ואח\"כ", "נשאל", "על", "השני", "ואי", "אמרת", "נשאל", "אע\"פ", "שלא", "חל", "נדר", "אי", "בעי", "על", "האי", "ניתשיל", "ברישא", "אי", "בעי", "על", "האי", "ניתשיל", "ברישא"]

abbrev orderMatters3021 (vowTakesEffect : Bool) : Bool := vowTakesEffect

theorem textualCase  :
    ((words.drop 10).take 7 = ["נשאל", "על", "הראשון", "ואח\"כ", "נשאל", "על", "השני"]) ∧
    (orderMatters3021 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 6 = ["אי", "בעי", "על", "האי", "ניתשיל", "ברישא"]) ∧
    (orderMatters3021 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DissolveTheFirstVowFirst
