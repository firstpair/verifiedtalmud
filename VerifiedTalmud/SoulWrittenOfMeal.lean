import VerifiedTalmud.Catalog
/-! 104b:8. Asked. Soul written. -/
namespace Talmud.SoulWrittenOfMeal
open Catalog

def words : List String := ["אלא", "עולה", "מאי", "טעמא", "דכתיב", "(במדבר", "כט,", "לט)", "לעולותיכם", "מנחה", "נמי", "הא", "כתיב", "(במדבר", "כט,", "לט)", "למנחותיכם", "אלא", "משום", "דכתיב", "בה", "(ויקרא", "ב,", "א)", "נפש"]

abbrev soul4397 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["אלא", "עולה", "מאי", "טעמא"]) ∧
    (soul4397 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 4 = ["אלא", "משום", "דכתיב", "בה"]) ∧
    (soul4397 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SoulWrittenOfMeal
