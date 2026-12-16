import VerifiedTalmud.Catalog
/-! 91b:13. Use the present dawn as the first appointed instant since creation. This is the angel’s answer to Jacob. The request to depart coincides with the appointed turn to sing. -/
namespace Talmud.FirstTurnToSingAtDawn
open Catalog

def words : List String := ["(בראשית", "לב,", "כז)", "ויאמר", "שלחני", "כי", "עלה", "השחר", "אמר", "לו", "גנב", "אתה", "או", "קוביוסטוס", "אתה", "שמתיירא", "מן", "השחר", "אמר", "לו", "מלאך", "אני", "ומיום", "שנבראתי", "לא", "הגיע", "זמני", "לומר", "שירה", "עד", "עכשיו"]

abbrev turn591 (now appointed : Nat) := now = appointed

theorem textualCase (t dawn : Nat) :
    ((words.drop 20).take 9 = ["מלאך", "אני", "ומיום", "שנבראתי", "לא", "הגיע", "זמני", "לומר", "שירה"]) ∧
    (t < dawn → ¬ turn591 t dawn) := by
  refine ⟨by decide, ?_⟩
  unfold turn591
  omega

theorem consequence (dawn : Nat) :
    ((words.drop 29).take 2 = ["עד", "עכשיו"]) ∧
    (turn591 dawn dawn) := by
  refine ⟨by decide, ?_⟩
  unfold turn591
  omega

end Talmud.FirstTurnToSingAtDawn
