import VerifiedTalmud.Catalog
/-! 36a:1. The interpretation concerns the words used to administer the oath. Either an ala or explicit oath language suffices on this dimension. Other conditions of liability are held fixed. The split reading of Leviticus 5:1 matters precisely when one expression occurs alone. -/
namespace Talmud.TheVoiceAndTheAla
open Catalog

def words : List String := ["ומנין", "לעשות", "(אלה", "שאין", "עמה", "שבועה", "כאלה", "שיש", "עמה", "שבועה)", "ושבועה", "שאין", "עמה", "אלה", "כשבועה", "שיש", "עמה", "אלה", "תלמוד", "לומר", "(ויקרא", "ה,", "א)", "ושמעה", "קול", "אלה", "ושמעה", "אלה", "ושמעה", "קול"]

abbrev heard893 (ala oath : Bool) := ala || oath

theorem textualCase (other : Bool) :
    ((words.drop 10).take 8 = ["ושבועה", "שאין", "עמה", "אלה", "כשבועה", "שיש", "עמה", "אלה"]) ∧
    (heard893 true other = heard893 true true ∧ heard893 other true = heard893 true true) := by
  refine ⟨by decide, ?_⟩
  cases other <;> decide

theorem consequence (a o : Bool) :
    ((words.drop 23).take 7 = ["ושמעה", "קול", "אלה", "ושמעה", "אלה", "ושמעה", "קול"]) ∧
    (heard893 a o ≠ (a && o) ↔ a ≠ o) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases o <;> decide

end Talmud.TheVoiceAndTheAla
