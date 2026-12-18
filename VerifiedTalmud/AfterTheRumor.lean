import VerifiedTalmud.Catalog
/-! 107a:8–9. The flag says whether a death rumor was heard. It stands. -/
namespace Talmud.AfterTheRumor
open Catalog

def paragraph8 : List String := ["הכא", "נמי", "בששמעו", "בו", "שמת", "והא", "אם", "בא", "ואמר", "קאמר", "אם", "בא", "לאחר", "שמועה"]
def paragraph9 : List String := ["ת\"ש", "מי", "שהלך", "למדינת", "הים", "ואשתו", "תובעת", "מזונות", "ואם", "בא", "ואמר", "צאי", "מעשה", "ידיך", "במזונותיך", "רשאי", "קדמו", "בית", "דין", "ופסקו", "מה", "שפסקו", "פסקו", "הכא", "נמי", "בששמעו", "בו", "שמת"]

def words : List String := paragraph8 ++ paragraph9
abbrev stands3288 (heardDeath : Bool) : Bool := heardDeath

theorem textualCase  :
    ((words.drop 0).take 5 = ["הכא", "נמי", "בששמעו", "בו", "שמת"]) ∧
    (stands3288 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 30).take 7 = ["קדמו", "בית", "דין", "ופסקו", "מה", "שפסקו", "פסקו"]) ∧
    (stands3288 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AfterTheRumor
