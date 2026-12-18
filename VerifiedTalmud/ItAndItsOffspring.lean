import VerifiedTalmud.Catalog
/-! 79a:1. “It” for males; the flag says male. Both. -/
namespace Talmud.ItAndItsOffspring
open Catalog

def words : List String := ["ולחנניה", "כתיב", "אותו", "דמשמע", "זכר", "וכתיב", "בנו", "מי", "שבנו", "כרוך", "אחריו", "דמשמע", "נקבה", "הלכך", "נוהג", "בין", "בזכרים", "בין", "בנקבות"]

abbrev applies3416 (male : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["ולחנניה", "כתיב", "אותו", "דמשמע", "זכר"]) ∧
    (applies3416 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 6 = ["הלכך", "נוהג", "בין", "בזכרים", "בין", "בנקבות"]) ∧
    (applies3416 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ItAndItsOffspring
