import VerifiedTalmud.Catalog
/-! 4a:1. The flag says whether the kinds match. Levites instead of firstborn. -/
namespace Talmud.LevitesForFirstborn
open Catalog

def words : List String := ["גמ׳", "אינהו", "פטרי", "אדם", "אדם", "פטר", "בהמה", "בהמה", "פטרה", "דכתיב", "(במדבר", "ג,", "מה)", "קח", "את", "הלוים", "תחת", "בכור", "בבני", "ישראל", "ואת", "בהמת", "הלוים", "תחת", "בהמתם"]

abbrev exempts3327 (sameKind : Bool) : Bool := sameKind

theorem textualCase  :
    ((words.drop 1).take 8 = ["אינהו", "פטרי", "אדם", "אדם", "פטר", "בהמה", "בהמה", "פטרה"]) ∧
    (exempts3327 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 7 = ["קח", "את", "הלוים", "תחת", "בכור", "בבני", "ישראל"]) ∧
    (exempts3327 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LevitesForFirstborn
