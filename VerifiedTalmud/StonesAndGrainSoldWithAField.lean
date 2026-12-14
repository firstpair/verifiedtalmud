import VerifiedTalmud.Catalog
/-! 68b:9–10. The first flag marks items that serve the field; the second marks items attached to the ground. The first flag marks the phrase “it and everything in it”; with it even detached grain and stones not needed for the field pass. -/
namespace Talmud.StonesAndGrainSoldWithAField
open Catalog

def paragraph9 : List String := ["מתני׳", "המוכר", "את", "השדה", "מכר", "את", "האבנים", "שהם", "לצרכה", "ואת", "הקנים", "שבכרם", "שהם", "לצרכו", "ואת", "התבואה", "שהיא", "מחוברת", "לקרקע", "ואת", "חיצת", "הקנים", "שהיא", "פחותה", "מבית", "רובע", "ואת", "השומירה", "שאינה", "עשויה", "בטיט", "ואת", "החרוב", "שאינו", "מורכב", "ואת", "בתולת", "השקמה"]
def paragraph10 : List String := ["אבל", "לא", "מכר", "לא", "את", "האבנים", "שאינן", "לצרכה", "ולא", "את", "הקנים", "שבכרם", "שאינן", "לצרכו", "ולא", "את", "התבואה", "שהיא", "תלושה", "מן", "הקרקע", "בזמן", "שאמר", "לו", "היא", "וכל", "מה", "שבתוכה", "הרי", "כולן", "מכורין", "בין", "כך", "ובין", "כך", "לא", "מכר", "לא", "את", "חיצת", "הקנים", "שהיא", "בית", "רובע", "ולא", "את", "השומירה", "שהיא", "עשויה", "בטיט", "ולא", "את", "החרוב", "המורכב", "ולא", "את", "סדן", "השקמה:"]

def words : List String := paragraph9 ++ paragraph10
abbrev soldWithField (needed attached : Bool) : Bool := needed && attached
abbrev allSold (everythingInIt needed attached : Bool) : Bool := everythingInIt || soldWithField needed attached

theorem textualCase (n : Bool) :
    ((words.drop 4).take 5 = ["מכר", "את", "האבנים", "שהם", "לצרכה"]) ∧
    (soldWithField n true = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n a : Bool) :
    ((words.drop 62).take 7 = ["היא", "וכל", "מה", "שבתוכה", "הרי", "כולן", "מכורין"]) ∧
    (allSold true n a = true ∧ (allSold false true a = true ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases a <;> decide

end Talmud.StonesAndGrainSoldWithAField
