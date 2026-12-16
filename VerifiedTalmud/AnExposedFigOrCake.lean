import VerifiedTalmud.Catalog
/-! 123a:8. The fig is in straw and the cake in coals. Partial exposure suffices for this ruling. When exposure is fixed, the two materials differ but permission remains identical. With neither item exposed both are prohibited. -/
namespace Talmud.AnExposedFigOrCake
open Catalog

def words : List String := ["ואת", "הכוש", "ואת", "הכרכר", "כו':", "ת\"ר", "פגה", "שטמנה", "בתבן", "וחררה", "שטמנה", "בגחלים", "אם", "מגולה", "מקצתה", "מותר", "לטלטלה", "ואם", "לאו", "אסור", "לטלטלה"]

abbrev move476 (fig exposed : Bool) := (if fig then "straw" else "coals",exposed)

theorem textualCase (f : Bool) :
    ((words.drop 6).take 6 = ["פגה", "שטמנה", "בתבן", "וחררה", "שטמנה", "בגחלים"] ∧
     (words.drop 12).take 5 = ["אם", "מגולה", "מקצתה", "מותר", "לטלטלה"]) ∧
    ((move476 f true).2 = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (e : Bool) :
    ((words.drop 12).take 9 = ["אם", "מגולה", "מקצתה", "מותר", "לטלטלה", "ואם", "לאו", "אסור", "לטלטלה"]) ∧
    ((move476 true e).2 = (move476 false e).2 ∧ (move476 false false).2 = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.AnExposedFigOrCake
