import VerifiedTalmud.Catalog
/-! 8b:3–4. Combine two separate checks. The husband reports regret to an already assembled panel and the scholar is outside his teacher’s jurisdiction. Fix the teacher’s locality. For excommunication a qualified individual suffices even without a panel. -/
namespace Talmud.TheAssembledPanelAndTheSingleExpert
open Catalog

def paragraph3 : List String := ["שמע", "מינה", "תלת", "שמע", "מינה", "בעל", "נעשה", "שליח", "לחרטת", "אשתו", "ושמע", "מינה", "לא", "שרי", "למישרי", "נדרא", "באתרא", "דרביה", "ושמע", "מינה", "כי", "מכנפין", "שפיר", "דמי"]
def paragraph4 : List String := ["ושמתא", "אפילו", "באתרא", "דרביה", "ויחיד", "מומחה", "שרי", "שמתא"]

def words : List String := paragraph3 ++ paragraph4
abbrev vowRoute (assembled teacherHere : Bool) := assembled && !teacherHere
abbrev banRoute (expert assembled : Bool) := expert || assembled

theorem textualCase (a t : Bool) :
    ((words.drop 5).take 5 = ["בעל", "נעשה", "שליח", "לחרטת", "אשתו"] ∧
     (words.drop 12).take 6 = ["לא", "שרי", "למישרי", "נדרא", "באתרא", "דרביה"] ∧
     (words.drop 20).take 4 = ["כי", "מכנפין", "שפיר", "דמי"]) ∧
    (vowRoute a t = true ↔ a = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases t <;> decide

theorem consequence (a : Bool) :
    ((words.drop 24).take 8 = ["ושמתא", "אפילו", "באתרא", "דרביה", "ויחיד", "מומחה", "שרי", "שמתא"]) ∧
    (banRoute true a = true ∧ vowRoute a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheAssembledPanelAndTheSingleExpert
