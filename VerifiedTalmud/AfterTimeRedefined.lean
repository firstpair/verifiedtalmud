import VerifiedTalmud.Catalog
/-! 14b:20–21. The first flag records that blood was found, the second that the time had passed. After the time they are impure from doubt and bring no offering. The shorter frame is reaching for a cloth and examining; the longer is getting down from the bed and washing, which the answer assigns to a dispute. The disputants appear only as abbreviations and are not named. -/
namespace Talmud.AfterTimeRedefined
open Catalog

def paragraph20 : List String := ["והא", "קתני", "עלה", "נמצא", "על", "שלה", "לאחר", "זמן", "טמאין", "מספק", "ופטורין", "מן", "הקרבן", "איזהו", "אחר", "זמן", "כדי", "שתרד", "מן", "המטה", "ותדיח", "פניה"]
def paragraph21 : List String := ["ה\"ק", "איזהו", "אחר", "זמן", "כדי", "שתושיט", "ידה", "לתחת", "הכר", "או", "לתחת", "הכסת", "ותטול", "עד", "ותבדוק", "בו", "וכדי", "שתרד", "מן", "המטה", "ותדיח", "את", "פניה", "מחלוקת", "ר\"ע", "וחכמים"]

def words : List String := paragraph20 ++ paragraph21
abbrev liableForOffering (found afterTime : Bool) := found && !afterTime

theorem textualCase (f : Bool) :
    ((words.drop 8).take 5 = ["טמאין", "מספק", "ופטורין", "מן", "הקרבן"]) ∧
    (liableForOffering f true = false ∧ (liableForOffering f false = true ↔ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (short longer : Nat) :
    ((words.drop 26).take 12 = ["כדי", "שתושיט", "ידה", "לתחת", "הכר", "או", "לתחת", "הכסת", "ותטול", "עד", "ותבדוק", "בו"]) ∧
    (short = 1 → longer = 1 → short + longer = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AfterTimeRedefined
