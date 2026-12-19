import VerifiedTalmud.Catalog
/-! 86a:13–15. The discussion confines the paired change in return and misuse for limbs to the hardened intermediate state. Substantial flesh still returns and ash does not. For coals and disqualified offerings test return alone. Only the suitability test is shared. Given different suitability for two stations, their results can differ despite that common rule. -/
namespace Talmud.ACharredLimbAtMidnight
open Catalog

def paragraph13 : List String := ["מתני׳", "וכולן", "שפקעו", "מעל", "גבי", "המזבח", "לא", "יחזיר", "וכן", "גחלת", "שפקעה", "מעל", "גבי", "המזבח", "לא", "יחזיר", "איברים", "שפקעו", "מעל", "גבי", "המזבח", "קודם", "חצות", "יחזיר", "ומועלין", "בהן", "לאחר", "חצות", "לא", "יחזיר", "ואין", "מועלין", "בהם"]
def paragraph14 : List String := ["כשם", "שהמזבח", "מקדש", "את", "הראוי", "לו", "כך", "הכבש", "מקדש", "כשם", "שהמזבח", "והכבש", "מקדשין", "את", "הראוי", "להן", "כך", "הכלים", "מקדשין:"]
def paragraph15 : List String := ["גמ׳", "ה\"ד", "אי", "דאית", "בהו", "ממש", "אפילו", "לאחר", "חצות", "נמי", "אי", "דלית", "בהו", "ממש", "אפי'", "קודם", "חצות", "נמי", "לא", "לא", "צריכא"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
def context86bp1 : List String := ["בשרירי", "מנא", "הני", "מילי"]
inductive Object where
  | unfit | coal | flesh | hardened | ash
  deriving DecidableEq
inductive Station where
  | altar | ramp | vessel
  deriving DecidableEq
def restore (before : Bool) : Object → Bool
  | .flesh => true
  | .hardened => before
  | _ => false
def sanctifies (s : Station) (suitable : Bool) := match s with
  | .altar | .ramp | .vessel => suitable

theorem textualCase (x : Object) :
    ((words.drop 1).take 7 = ["וכולן", "שפקעו", "מעל", "גבי", "המזבח", "לא", "יחזיר"] ∧
     (words.drop 9).take 7 = ["גחלת", "שפקעה", "מעל", "גבי", "המזבח", "לא", "יחזיר"] ∧
     (words.drop 21).take 12 = ["קודם", "חצות", "יחזיר", "ומועלין", "בהן", "לאחר", "חצות", "לא", "יחזיר", "ואין", "מועלין", "בהם"] ∧
     (words.drop 54).take 8 = ["אי", "דאית", "בהו", "ממש", "אפילו", "לאחר", "חצות", "נמי"] ∧
     (words.drop 62).take 9 = ["אי", "דלית", "בהו", "ממש", "אפי'", "קודם", "חצות", "נמי", "לא"]) ∧
    (((context86bp1.drop 0).take 1 = ["בשרירי"]) ∧ ((restore true x ≠ restore false x ↔ x = .hardened) ∧ restore false .flesh = true ∧ restore true .ash = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (a b : Station) (x y : Bool) :
    ((words.drop 33).take 9 = ["כשם", "שהמזבח", "מקדש", "את", "הראוי", "לו", "כך", "הכבש", "מקדש"] ∧
     (words.drop 49).take 3 = ["כך", "הכלים", "מקדשין:"]) ∧
    (sanctifies a x = sanctifies b y ↔ x = y) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> rfl

end Talmud.ACharredLimbAtMidnight
