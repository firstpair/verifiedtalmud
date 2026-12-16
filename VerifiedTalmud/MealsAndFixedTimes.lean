import VerifiedTalmud.Catalog
/-! 20b:7. The suggestion invokes the morning and evening language of Exodus to exempt women even after a qualifying meal. The mishna obligates women after a qualifying meal. This test does not decide the legal level of the duty. -/
namespace Talmud.MealsAndFixedTimes
open Catalog

def words : List String := ["ובברכת", "המזון:", "פשיטא", "מהו", "דתימא", "הואיל", "וכתיב", "(שמות", "טז,", "ח)", "בתת", "ה'", "לכם", "בערב", "בשר", "לאכל", "ולחם", "בבקר", "לשבע", "כמצות", "עשה", "שהזמן", "גרמא", "דמי", "קמ\"ל:"]

abbrev grace144 (meal fixedTimeExemption : Bool) := meal && !fixedTimeExemption

theorem textualCase  :
    ((words.drop 19).take 5 = ["כמצות", "עשה", "שהזמן", "גרמא", "דמי"]) ∧
    (grace144 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    ((words.drop 0).take 2 = ["ובברכת", "המזון:"] ∧
     (words.drop 24).take 1 = ["קמ\"ל:"]) ∧
    (grace144 m false = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MealsAndFixedTimes
