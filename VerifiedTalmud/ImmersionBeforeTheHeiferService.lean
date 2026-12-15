import VerifiedTalmud.Catalog
/-! 21a:1–2. Assume immersion and prior sanctification of hands and feet. Compare the reported procedure with the competing requirement. The reply preserves resemblance to Temple service as an independent requirement. -/
namespace Talmud.ImmersionBeforeTheHeiferService
open Catalog

def paragraph1 : List String := ["והא", "פרה", "דטמויי", "מטמינן", "ליה", "דתנן", "מטמאין", "היו", "הכהן", "השורף", "את", "הפרה", "ומטבילין", "אותו", "להוציא", "מלבן", "של", "צדוקין", "שהיו", "אומרים", "במעורבי", "שמש", "היתה", "נעשית", "ש\"מ", "לא", "פסלה", "בה", "(מחשבת)", "טומאה"]
def paragraph2 : List String := ["שאני", "פרה", "הואיל", "דטבול", "יום", "לא", "פסיל", "בה", "אי", "הכי", "למה", "לי", "דמקדש", "כעין", "עבודה", "[בעינן]"]

def words : List String := paragraph1 ++ paragraph2
abbrev ready (heifer sunset sanctified : Bool) := (heifer || sunset) && sanctified

theorem textualCase (s : Bool) :
    ((words.drop 12).take 6 = ["ומטבילין", "אותו", "להוציא", "מלבן", "של", "צדוקין"] ∧
     (words.drop 18).take 6 = ["שהיו", "אומרים", "במעורבי", "שמש", "היתה", "נעשית"]) ∧
    (ready true s true ≠ ready false s true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s h : Bool) :
    ((words.drop 30).take 8 = ["שאני", "פרה", "הואיל", "דטבול", "יום", "לא", "פסיל", "בה"] ∧
     (words.drop 38).take 8 = ["אי", "הכי", "למה", "לי", "דמקדש", "כעין", "עבודה", "[בעינן]"]) ∧
    (ready true s h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

end Talmud.ImmersionBeforeTheHeiferService
