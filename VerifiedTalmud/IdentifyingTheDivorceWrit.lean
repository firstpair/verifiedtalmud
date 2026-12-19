import VerifiedTalmud.Catalog
/-! 78a:12. In both discovery cases, reading alone does not satisfy the stated identification requirement. Other conditions for delivery are held separate. For each case the Mishnah calls for the husband to identify the document as her get. -/
namespace Talmud.IdentifyingTheDivorceWrit
open Catalog

def words : List String := ["מתני׳", "אמר", "לה", "כנסי", "שטר", "חוב", "זה", "או", "שמצאתו", "מאחוריו", "קוראה", "והרי", "הוא", "גיטה", "אינו", "גט", "עד", "שיאמר", "לה", "הא", "גיטיך"]

inductive Discovery where
  | calledDebtNote | foundBehindHim
  deriving DecidableEq
def identificationSatisfied (_ : Discovery) (husbandIdentifies : Bool) := husbandIdentifies

theorem textualCase (d : Discovery) :
    ((words.drop 3).take 7 = ["כנסי", "שטר", "חוב", "זה", "או", "שמצאתו", "מאחוריו"] ∧
     (words.drop 10).take 4 = ["קוראה", "והרי", "הוא", "גיטה"]) ∧
    (identificationSatisfied d false = false) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (h : Bool) :
    ((words.drop 14).take 7 = ["אינו", "גט", "עד", "שיאמר", "לה", "הא", "גיטיך"]) ∧
    (identificationSatisfied .calledDebtNote h = identificationSatisfied .foundBehindHim h) := by
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.IdentifyingTheDivorceWrit
