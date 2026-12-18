import VerifiedTalmud.Catalog
/-! 72a:3–4. Count principal and interest. The flag says whether the interest was converted before the conversion. Principal only. -/
namespace Talmud.InterestBeforeConversion
open Catalog

def paragraph3 : List String := ["תנו", "רבנן", "ישראל", "שלוה", "מעות", "מן", "הנכרי", "ברבית", "וזקפן", "עליו", "במלוה", "ונתגייר", "אם", "קודם", "שנתגייר", "זקפן", "עליו", "במלוה", "גובה", "את", "הקרן", "וגובה", "את", "הרבית", "ואם", "לאחר", "שנתגייר", "זקפן", "עליו", "במלוה", "גובה", "את", "הקרן", "ואינו", "גובה", "את", "הרבית"]
def paragraph4 : List String := ["וכן", "נכרי", "שלוה", "מעות", "מישראל", "ברבית", "וזקפן", "עליו", "במלוה", "ונתגייר", "אם", "עד", "שלא", "נתגייר", "זקפן", "עליו", "במלוה", "גובה", "את", "הקרן", "וגובה", "את", "הרבית", "אם", "משנתגייר", "זקפן", "עליו", "במלוה", "גובה", "את", "הקרן", "ואינו", "גובה", "את", "הרבית"]

def words : List String := paragraph3 ++ paragraph4
abbrev collects2267 (convertedBefore : Bool) : Nat := if convertedBefore then 2 else 1

theorem textualCase  :
    ((words.drop 12).take 12 = ["אם", "קודם", "שנתגייר", "זקפן", "עליו", "במלוה", "גובה", "את", "הקרן", "וגובה", "את", "הרבית"]) ∧
    (collects2267 true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 13 = ["ואם", "לאחר", "שנתגייר", "זקפן", "עליו", "במלוה", "גובה", "את", "הקרן", "ואינו", "גובה", "את", "הרבית"]) ∧
    (collects2267 false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InterestBeforeConversion
