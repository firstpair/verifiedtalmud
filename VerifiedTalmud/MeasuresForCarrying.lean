import VerifiedTalmud.Catalog
/-! 78b:3. A handle for an Egyptian basket. To grease under a small cake. -/
namespace Talmud.MeasuresForCarrying
open Catalog

def words : List String := ["גמ׳", "חבל", "נמי", "ליחייב", "כדי", "לעשות", "תלאי", "לנפה", "ולכברה", "כיון", "דחריק", "במנא", "לא", "עבדי", "אינשי", "תנו", "רבנן", "הוצין", "כדי", "לעשות", "אוזן", "לסל", "כפיפה", "מצרית", "סיב", "אחרים", "אומרים", "כדי", "ליתן", "על", "פי", "משפך", "קטן", "לסנן", "את", "היין", "רבב", "כדי", "לסוך", "תחת", "אספגין", "קטנה", "וכמה", "שיעורה", "כסלע", "והתניא", "כגרוגרת", "אידי", "ואידי", "חד", "שיעורא", "הוא", "מוכין", "כדי", "לעשות", "כדור", "קטנה", "וכמה", "שיעורו", "כאגוז:"]

abbrev measures2781 : List String := ["palm leaves","bast","grease"]

theorem textualCase  :
    ((words.drop 17).take 7 = ["הוצין", "כדי", "לעשות", "אוזן", "לסל", "כפיפה", "מצרית"]) ∧
    (measures2781.head? = some "palm leaves") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 36).take 5 = ["רבב", "כדי", "לסוך", "תחת", "אספגין"]) ∧
    (measures2781.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeasuresForCarrying
