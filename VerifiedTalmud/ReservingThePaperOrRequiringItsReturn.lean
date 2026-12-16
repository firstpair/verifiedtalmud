import VerifiedTalmud.Catalog
/-! 75a:7. The first formula withholds ownership of the physical document. Neither performance nor absence of a return condition supplies the missing transfer. Model the conditional transfer with fulfillment of the stipulated return. The distinction is between retaining the paper throughout and receiving it back after transfer. -/
namespace Talmud.ReservingThePaperOrRequiringItsReturn
open Catalog

def words : List String := ["ת\"ר", "הרי", "זה", "גיטיך", "והנייר", "שלי", "אינה", "מגורשת", "על", "מנת", "שתחזירי", "לי", "את", "הנייר", "מגורשת"]

abbrev effective171 (reserved returnRequired returned : Bool) := !reserved && (!returnRequired || returned)

theorem textualCase (c r : Bool) :
    ((words.drop 1).take 7 = ["הרי", "זה", "גיטיך", "והנייר", "שלי", "אינה", "מגורשת"]) ∧
    (effective171 true c r = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 8).take 7 = ["על", "מנת", "שתחזירי", "לי", "את", "הנייר", "מגורשת"]) ∧
    (effective171 false true r ≠ effective171 true false r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ReservingThePaperOrRequiringItsReturn
