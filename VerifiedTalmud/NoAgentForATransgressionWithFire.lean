import VerifiedTalmud.Catalog
/-! 42b:6–7. The first flag marks a competent agent, the second that fire was sent with him. The competent agent is liable; the sender is exempt. The first flag marks agency for a transgression, the second a competent agent. There is no agency for a transgression, so the sender is exempt. The paragraphs name no one. -/
namespace Talmud.NoAgentForATransgressionWithFire
open Catalog

def paragraph6 : List String := ["והא", "דתנן", "השולח", "את", "הבעירה", "ביד", "חרש", "שוטה", "וקטן", "פטור", "מדיני", "אדם", "וחייב", "בדיני", "שמים", "שילח", "ביד", "פיקח", "פיקח", "חייב"]
def paragraph7 : List String := ["ואמאי", "נימא", "שלוחו", "של", "אדם", "כמותו", "שאני", "התם", "דאין", "שליח", "לדבר", "עבירה", "דאמרינן", "דברי", "הרב", "ודברי", "תלמיד", "דברי", "מי", "שומעים"]

def words : List String := paragraph6 ++ paragraph7
abbrev agentLiable (competent sentFire : Bool) := competent && sentFire
abbrev senderLiable (agentForSin agentCompetent : Bool) := !(agentForSin && agentCompetent)

theorem textualCase (s : Bool) :
    ((words.drop 15).take 5 = ["שילח", "ביד", "פיקח", "פיקח", "חייב"]) ∧
    (agentLiable true true = true ∧ agentLiable false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    ((words.drop 28).take 4 = ["דאין", "שליח", "לדבר", "עבירה"]) ∧
    (senderLiable true true = false ∧ senderLiable false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.NoAgentForATransgressionWithFire
