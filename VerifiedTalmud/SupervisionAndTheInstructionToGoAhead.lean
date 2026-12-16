import VerifiedTalmud.Catalog
/-! 69a:10. With the original presumption intact and no announced delay, even going more than a mil does not by itself reverse the ruling. Once he says he will follow, the workers can rely on his absence when they pass out of sight. -/
namespace Talmud.SupervisionAndTheInstructionToGoAhead
open Catalog

def words : List String := ["גמ׳", "היכי", "דמי", "בחזקת", "המשתמר", "כדתניא", "הרי", "שהיו", "חמריו", "ופועליו", "טעונין", "טהרות", "אפילו", "הפליג", "מהן", "יותר", "ממיל", "טהרותיו", "טהורות", "ואם", "אמר", "להן", "לכו", "ואני", "בא", "אחריכם", "כיון", "שנתעלמה", "עינו", "מהם", "טהרותיו", "טמאות"]

abbrev presumed123 (announced lostSight : Bool) := !(announced && lostSight)

theorem textualCase (l : Bool) :
    ((words.drop 12).take 7 = ["אפילו", "הפליג", "מהן", "יותר", "ממיל", "טהרותיו", "טהורות"]) ∧
    (presumed123 false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a l : Bool) :
    ((words.drop 19).take 7 = ["ואם", "אמר", "להן", "לכו", "ואני", "בא", "אחריכם"] ∧
     (words.drop 26).take 6 = ["כיון", "שנתעלמה", "עינו", "מהם", "טהרותיו", "טמאות"]) ∧
    (presumed123 a l = false ↔ a = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases l <;> decide

end Talmud.SupervisionAndTheInstructionToGoAhead
