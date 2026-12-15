import VerifiedTalmud.Catalog
/-! 6a:12–14. Restrict to violations before sacrifice. Compare hypotheses without resolving the dilemma. Count independently chargeable sins against one burnt offering for several positive duties, all before designation. -/
namespace Talmud.AtonementAfterDesignation
open Catalog

def paragraph12 : List String := ["איבעיא", "להו", "אעשה", "דלאחר", "הפרשה", "מכפרא", "או", "לא", "מכפרא"]
def paragraph13 : List String := ["מי", "אמרינן", "מידי", "דהוה", "אחטאת", "מה", "חטאת", "דקודם", "הפרשה", "אין", "דלאחר", "הפרשה", "לא", "אף", "הכא", "נמי", "דקודם", "הפרשה", "אין", "לאחר", "הפרשה", "לא"]
def paragraph14 : List String := ["או", "דלמא", "לא", "דמיא", "לחטאת", "דחטאת", "על", "כל", "חטא", "וחטא", "בעי", "לאיתויי", "חדא", "חטאת", "והכא", "כיון", "דאיכא", "כמה", "עשה", "גביה", "מכפרא", "אעשה", "דלאחר", "הפרשה", "נמי", "מכפרא"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev coversViolation (later extendedScope : Bool) := !later || extendedScope
abbrev separateOfferings (violations : Nat) := violations

theorem textualCase (l : Bool) :
    ((words.drop 2).take 7 = ["אעשה", "דלאחר", "הפרשה", "מכפרא", "או", "לא", "מכפרא"] ∧
     (words.drop 16).take 6 = ["דקודם", "הפרשה", "אין", "דלאחר", "הפרשה", "לא"]) ∧
    (coversViolation l true ≠ coversViolation l false ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (n : Nat) :
    ((words.drop 37).take 8 = ["על", "כל", "חטא", "וחטא", "בעי", "לאיתויי", "חדא", "חטאת"] ∧
     (words.drop 46).take 6 = ["כיון", "דאיכא", "כמה", "עשה", "גביה", "מכפרא"]) ∧
    (1 < separateOfferings n ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold separateOfferings
  omega

end Talmud.AtonementAfterDesignation
