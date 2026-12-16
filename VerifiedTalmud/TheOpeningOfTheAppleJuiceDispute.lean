import VerifiedTalmud.Catalog
/-! 53b:18. The object appears on 54a. For offerings requiring leaven, the first view rejects apple juice because it fails to produce proper leavening. The test concerns this requirement alone. The reported dissent treats the juice as producing proper leavening. Neither opinion here prohibits leavening these offerings by every method. -/
namespace Talmud.TheOpeningOfTheAppleJuiceDispute
open Catalog

def words : List String := ["ת\"ר", "אין", "מחמיצין"]

abbrev usable719 (properLeaven required : Bool) := !required || properLeaven

theorem textualCase (r : Bool) :
    ((words.drop 0).take 3 = ["ת\"ר", "אין", "מחמיצין"]) ∧
    (usable719 false r = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 0).take 3 = ["ת\"ר", "אין", "מחמיצין"]) ∧
    (usable719 false r ≠ usable719 true r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheOpeningOfTheAppleJuiceDispute
