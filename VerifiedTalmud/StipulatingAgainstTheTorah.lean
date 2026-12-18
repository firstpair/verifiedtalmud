import VerifiedTalmud.Catalog
/-! 84b:4. The flag says whether the condition is against the Torah. Void. -/
namespace Talmud.StipulatingAgainstTheTorah
open Catalog

def words : List String := ["ותיפוק", "ליה", "דמתנה", "על", "מה", "שכתוב", "בתורה", "הוא", "וכל", "המתנה", "על", "מה", "שכתוב", "בתורה", "תנאו", "בטל"]

abbrev valid3425 (againstTorah : Bool) : Bool := !againstTorah

theorem textualCase  :
    ((words.drop 0).take 8 = ["ותיפוק", "ליה", "דמתנה", "על", "מה", "שכתוב", "בתורה", "הוא"]) ∧
    (valid3425 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 8 = ["וכל", "המתנה", "על", "מה", "שכתוב", "בתורה", "תנאו", "בטל"]) ∧
    (valid3425 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StipulatingAgainstTheTorah
