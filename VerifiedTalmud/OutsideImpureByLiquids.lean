import VerifiedTalmud.Catalog
/-! 38a:9–10. When liquids defile its outside only the outside is impure, while its inside, rim, ear and handles stay pure; when the inside is defiled all five parts are impure. By Torah law neither food nor liquid imparts impurity to a vessel; the Sages decreed it because of the liquids of a zav and a zava. -/
namespace Talmud.OutsideImpureByLiquids
open Catalog

def paragraph9 : List String := ["אי", "בטומאה", "דאורייתא", "ה\"נ", "הכא", "במאי", "עסקינן", "בטומאת", "משקין", "דרבנן", "דתנן", "כלי", "שנטמא", "אחוריו", "במשקין", "אחוריו", "טמאין", "תוכו", "אגנו", "אזנו", "וידיו", "טהורין", "נטמא", "תוכו", "כולו", "טמא"]
def paragraph10 : List String := ["דמדאורייתא", "אין", "אוכל", "מטמא", "כלי", "ואין", "משקה", "מטמא", "כלי", "ורבנן", "הוא", "דגזור", "משום", "משקה", "זב", "וזבה"]

def words : List String := paragraph9 ++ paragraph10
abbrev impureParts (insideTouched : Bool) : Nat := if insideTouched then 5 else 1
abbrev torahImpartsToVessel (source : String) (vessel : Bool) : Bool := !(vessel && (source == "food" || source == "liquid"))

theorem textualCase  :
    ((words.drop 15).take 11 = ["אחוריו", "טמאין", "תוכו", "אגנו", "אזנו", "וידיו", "טהורין", "נטמא", "תוכו", "כולו", "טמא"]) ∧
    (impureParts false = 1 ∧ impureParts true = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 9 = ["דמדאורייתא", "אין", "אוכל", "מטמא", "כלי", "ואין", "משקה", "מטמא", "כלי"]) ∧
    (torahImpartsToVessel "food" true = false ∧ torahImpartsToVessel "liquid" true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OutsideImpureByLiquids
