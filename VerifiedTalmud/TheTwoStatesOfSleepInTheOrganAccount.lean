import VerifiedTalmud.Catalog
/-! 61b:1. True means asleep. In this account the reversed arrangement and the ordinary one are precisely the two unequal states. Formalize only the classification in the teaching. Both asleep and both awake are grouped together. -/
namespace Talmud.TheTwoStatesOfSleepInTheOrganAccount
open Catalog

def words : List String := ["ריאה", "שואבת", "כל", "מיני", "משקין", "כבד", "כועס", "מרה", "זורקת", "בו", "טפה", "ומניחתו", "טחול", "שוחק", "קרקבן", "טוחן", "קיבה", "ישנה", "אף", "נעור", "נעור", "הישן", "ישן", "הנעור", "נמוק", "והולך", "לו", "תנא", "אם", "שניהם", "ישנים", "או", "שניהם", "נעורים", "מיד", "מת"]

abbrev immediate78 (stomach nose : Bool) := stomach == nose
abbrev reversed78 (stomach nose : Bool) := !stomach && nose

theorem textualCase (s n : Bool) :
    ((words.drop 16).take 4 = ["קיבה", "ישנה", "אף", "נעור"] ∧
     (words.drop 20).take 7 = ["נעור", "הישן", "ישן", "הנעור", "נמוק", "והולך", "לו"]) ∧
    (immediate78 s n = false ↔ reversed78 s n = true ∨ (s = true ∧ n = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases n <;> decide

theorem consequence (s n : Bool) :
    ((words.drop 27).take 9 = ["תנא", "אם", "שניהם", "ישנים", "או", "שניהם", "נעורים", "מיד", "מת"]) ∧
    (immediate78 (!s) (!n) = immediate78 s n) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases n <;> decide

end Talmud.TheTwoStatesOfSleepInTheOrganAccount
