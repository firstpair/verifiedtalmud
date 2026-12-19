import VerifiedTalmud.Catalog
/-! 14b:3. Model two possible channels for identifying a disputed case. A publicly known co-wife can supply the information even if no one expressly warns the other school. Assume the same practice of notification in both domains and no comparable publicity for individual objects. Knowledge in both settings then requires notification. -/
namespace Talmud.NotificationAndPublicKnowledge
open Catalog

def words : List String := ["ומאי", "אולמיה", "דהך", "מהך", "מהו", "דתימא", "צרה", "קלא", "אית", "לה", "קמ\"ל"]

def context14bp2 : List String := ["אלא", "ב\"ה", "מב\"ש", "למה", "לא", "נמנעו", "טהרות", "דב\"ש", "לב\"ה", "טמאות", "נינהו", "אלא", "לאו", "דמודעי", "להו", "שמע", "מינה"]
def canAvoid (told wellKnown : Bool) := told || wellKnown

theorem textualCase (famous : Bool) :
    ((words.drop 0).take 4 = ["ומאי", "אולמיה", "דהך", "מהך"] ∧
     (words.drop 4).take 6 = ["מהו", "דתימא", "צרה", "קלא", "אית", "לה"]) ∧
    (((context14bp2.drop 0).take 6 = ["אלא", "ב\"ה", "מב\"ש", "למה", "לא", "נמנעו"] ∧ (context14bp2.drop 11).take 6 = ["אלא", "לאו", "דמודעי", "להו", "שמע", "מינה"]) ∧ (canAvoid false famous = canAvoid true famous ↔ famous = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases famous <;> decide

theorem consequence (told famous : Bool) :
    ((words.drop 6).take 5 = ["צרה", "קלא", "אית", "לה", "קמ\"ל"]) ∧
    (((context14bp2.drop 0).take 6 = ["אלא", "ב\"ה", "מב\"ש", "למה", "לא", "נמנעו"] ∧ (context14bp2.drop 11).take 6 = ["אלא", "לאו", "דמודעי", "להו", "שמע", "מינה"]) ∧ ((canAvoid told famous = true ∧ canAvoid told false = true) ↔ told = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases told <;> cases famous <;> decide

end Talmud.NotificationAndPublicKnowledge
