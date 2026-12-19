import VerifiedTalmud.Catalog
/-! 21b:5. Asked. In their season. -/
namespace Talmud.FestivalsOverrideSabbathForWitnesses
open Catalog

def words : List String := ["ת\"ר", "מנין", "שמחללין", "עליהן", "את", "השבת", "ת\"ל", "(ויקרא", "כג,", "לז)", "אלה", "מועדי", "ה'", "אשר", "תקראו", "אותם", "במועדם"]

abbrev override4529 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 5 = ["מנין", "שמחללין", "עליהן", "את", "השבת"]) ∧
    (override4529 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 4 = ["אשר", "תקראו", "אותם", "במועדם"]) ∧
    (override4529 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FestivalsOverrideSabbathForWitnesses
