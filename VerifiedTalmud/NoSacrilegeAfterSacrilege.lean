import VerifiedTalmud.Catalog
/-! 55a:3. Desecrated? The flag says whether animal or vessel. -/
namespace Talmud.NoSacrilegeAfterSacrilege
open Catalog

def words : List String := ["וקדושת", "הגוף", "מי", "מתחלל", "והתנן", "אין", "מועל", "אחר", "מועל", "במוקדשין", "אלא", "בבהמה", "ובכלי", "שרת", "בלבד"]

abbrev afterOther4208 (animalOrVessel : Bool) : Bool := animalOrVessel

theorem textualCase  :
    ((words.drop 0).take 4 = ["וקדושת", "הגוף", "מי", "מתחלל"]) ∧
    (afterOther4208 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 10 = ["אין", "מועל", "אחר", "מועל", "במוקדשין", "אלא", "בבהמה", "ובכלי", "שרת", "בלבד"]) ∧
    (afterOther4208 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoSacrilegeAfterSacrilege
