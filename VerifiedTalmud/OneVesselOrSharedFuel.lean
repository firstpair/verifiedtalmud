import VerifiedTalmud.Catalog
/-! 20a:18. The frankincense shares a vessel with the meal offering. The blood and libations do not. Under the wood reading the shared need for fuel supplies the comparison irrespective of the vessel. -/
namespace Talmud.OneVesselOrSharedFuel
open Catalog

def words : List String := ["אלא", "לבונה", "באה", "עמה", "בכלי", "אחד", "[נסכים", "אין", "באין", "בכלי", "אחד]", "אבל", "עצים", "כי", "היכי", "דמתכשרא", "בהו", "מנחה", "הכי", "מתכשרא", "בהו", "כולהו", "קרבנות"]

abbrev comparable137 (wood sameVessel : Bool) := wood || sameVessel

theorem textualCase (v : Bool) :
    ((words.drop 1).take 10 = ["לבונה", "באה", "עמה", "בכלי", "אחד", "[נסכים", "אין", "באין", "בכלי", "אחד]"]) ∧
    (comparable137 false v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    ((words.drop 11).take 12 = ["אבל", "עצים", "כי", "היכי", "דמתכשרא", "בהו", "מנחה", "הכי", "מתכשרא", "בהו", "כולהו", "קרבנות"]) ∧
    (comparable137 true v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.OneVesselOrSharedFuel
