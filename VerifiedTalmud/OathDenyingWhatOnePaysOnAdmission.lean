import VerifiedTalmud.Catalog
/-! 36b:16–18. The first flag marks a payment owed on one’s own admission, the second a denial under oath; payment for a slave is a fine, not owed on admission. One who would pay on his own admission is liable for the oath; one who would not is exempt. -/
namespace Talmud.OathDenyingWhatOnePaysOnAdmission
open Catalog

def paragraph16 : List String := ["המית", "שורך", "את", "שורי", "והוא", "אומר", "לא", "המית", "משביעך", "אני", "ואמר", "אמן", "חייב", "המית", "שורך", "את", "עבדי", "והוא", "אומר", "לא", "המית", "משביעך", "אני", "ואמר", "אמן", "פטור"]
def paragraph17 : List String := ["אמר", "לו", "חבלת", "בי", "ועשית", "בי", "חבורה", "והוא", "אומר", "לא", "חבלתי", "ולא", "עשיתי", "בך", "חבורה", "משביעך", "אני", "ואמר", "אמן", "חייב", "אמר", "לו", "עבדו", "הפלת", "את", "שיני", "וסימית", "את", "עיני", "והוא", "אומר", "לא", "הפלתי", "ולא", "סימיתי", "משביעך", "אני", "ואמר", "אמן", "פטור"]
def paragraph18 : List String := ["זה", "הכלל", "כל", "המשלם", "על", "פי", "עצמו", "חייב", "ושאינו", "משלם", "על", "פי", "עצמו", "פטור:"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev liableForOath (paysOnAdmission deniedOnOath : Bool) : Bool := paysOnAdmission && deniedOnOath

theorem textualCase  :
    ((words.drop 13).take 4 = ["המית", "שורך", "את", "עבדי"]) ∧
    (liableForOath false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 68).take 6 = ["כל", "המשלם", "על", "פי", "עצמו", "חייב"]) ∧
    (liableForOath true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OathDenyingWhatOnePaysOnAdmission
