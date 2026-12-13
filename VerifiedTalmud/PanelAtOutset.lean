import VerifiedTalmud.Catalog
/-! 8b:1. The monetary phase in the reading attributed to Rava. -/
namespace Talmud.PanelAtOutset
open Catalog

def words : List String := ["מיתיבי", "וחכמים", "אומרים", "תבעו", "ממון", "בשלשה", "תבעו", "נפשות", "בעשרים", "ושלשה", "בשלמא", "(לרבא)", "תבעו", "ממון", "תחלה", "בשלשה", "תבעו", "נפשות", "תחלה", "אפילו", "ממון", "בעשרים", "ושלשה", "אלא", "לעולא", "קשיא"]

def judges (p : Person) (capitalFirst : Bool) :=
  if p = «rava» then if capitalFirst then 23 else 3 else 0
theorem increase : judges «rava» true = judges «rava» false + 20 ∧ (words.drop 8).take 2 = (words.drop 21).take 2 ∧
    words[5]? = words[15]? := by decide
theorem determine (x y : Bool) : judges «rava» x = judges «rava» y ↔ x = y := by cases x <;> cases y <;> decide

end Talmud.PanelAtOutset
