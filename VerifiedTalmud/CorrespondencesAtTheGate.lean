import VerifiedTalmud.Catalog
/-! 8b:18. The baraita pairs the doorway with the Gate of Nicanor. This indexes the literary correspondences in the account. The scarf is paired with uncovering, while the line about the face continues onto 9a:1. Each of the three motifs has a different response in the narrative. -/
namespace Talmud.CorrespondencesAtTheGate
open Catalog

def words : List String := ["וכן", "מצינו", "בסוטה", "שבמדה", "שמדדה", "בה", "מדדו", "לה", "היא", "עמדה", "על", "פתח", "ביתה", "ליראות", "לו", "לפיכך", "כהן", "מעמידה", "על", "שער", "נקנור", "ומראה", "קלונה", "לכל", "היא", "פרסה", "לו", "סודרין", "נאין", "על", "ראשה", "לפיכך", "כהן", "נוטל", "כפה", "מעל", "ראשה", "ומניחו", "תחת", "רגליה", "היא", "קשטה", "לו", "פניה", "לפיכך"]

def context9ap1 : List String := ["פניה", "מוריקות", "היא", "כחלה", "לו", "עיניה", "לפיכך", "עיניה", "בולטות", "היא", "קלעה", "לו", "את", "שערה", "לפיכך", "כהן", "סותר", "את", "שערה", "היא", "הראתה", "לו", "באצבע", "לפיכך", "ציפורניה", "נושרות", "היא", "חגרה", "לו", "בצילצול", "לפיכך", "כהן", "מביא", "חבל", "המצרי", "וקושר", "לה", "למעלה", "מדדיה", "היא", "פשטה", "לו", "את", "יריכה", "לפיכך", "יריכה", "נופלת"]
inductive Action where
  | doorway | covering | appearance
  deriving DecidableEq
inductive Response where
  | gate | uncovered | changedFace
  deriving DecidableEq
def parallel : Action → Response
  | .doorway => .gate
  | .covering => .uncovered
  | .appearance => .changedFace

theorem textualCase (x : Action) :
    ((words.drop 3).take 5 = ["שבמדה", "שמדדה", "בה", "מדדו", "לה"] ∧
     (words.drop 9).take 4 = ["עמדה", "על", "פתח", "ביתה"] ∧
     (words.drop 17).take 4 = ["מעמידה", "על", "שער", "נקנור"]) ∧
    ((context9ap1.drop 0).take 2 = ["פניה", "מוריקות"] ∧ (parallel x = .gate ↔ x = .doorway)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (a b : Action) :
    ((words.drop 24).take 5 = ["היא", "פרסה", "לו", "סודרין", "נאין"] ∧
     (words.drop 32).take 3 = ["כהן", "נוטל", "כפה"] ∧
     (words.drop 40).take 5 = ["היא", "קשטה", "לו", "פניה", "לפיכך"]) ∧
    ((context9ap1.drop 0).take 2 = ["פניה", "מוריקות"] ∧ (parallel .covering = .uncovered ∧ parallel .appearance = .changedFace ∧ (parallel a = parallel b ↔ a = b))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.CorrespondencesAtTheGate
