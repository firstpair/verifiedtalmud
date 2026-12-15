import VerifiedTalmud.Catalog
/-! 12a:8–9. In the Gemara’s proposed arrangement, reserve earnings up to the maintenance cost first. Use whole monetary units and consider only transfers from these earnings. -/
namespace Talmud.SurplusInTheCityOfRefuge
open Catalog

def paragraph8 : List String := ["תא", "שמע", "עבד", "שגלה", "לערי", "מקלט", "אין", "רבו", "חייב", "לזונו", "ולא", "עוד", "אלא", "שמעשה", "ידיו", "לרבו", "ש\"מ", "יכול", "הרב", "לומר", "לעבד", "עשה", "עמי", "ואיני", "זנך", "הכא", "במאי", "עסקינן", "דאמר", "לו", "צא", "מעשה", "ידיך", "למזונותיך"]
def paragraph9 : List String := ["אי", "הכי", "מעשה", "ידיו", "אמאי", "לרבו", "להעדפה"]

def words : List String := paragraph8 ++ paragraph9
abbrev retained (earned food : Nat) := min earned food
abbrev excess (earned food : Nat) := earned - food

theorem textualCase (e f : Nat) :
    ((words.drop 2).take 4 = ["עבד", "שגלה", "לערי", "מקלט"] ∧
     (words.drop 30).take 4 = ["צא", "מעשה", "ידיך", "למזונותיך"]) ∧
    (retained e f + excess e f = e) := by
  refine ⟨by decide, ?_⟩
  unfold retained excess; omega

theorem consequence (e f : Nat) :
    ((words.drop 34).take 7 = ["אי", "הכי", "מעשה", "ידיו", "אמאי", "לרבו", "להעדפה"]) ∧
    (0 < excess e f ↔ f < e) := by
  refine ⟨by decide, ?_⟩
  unfold excess; omega

end Talmud.SurplusInTheCityOfRefuge
