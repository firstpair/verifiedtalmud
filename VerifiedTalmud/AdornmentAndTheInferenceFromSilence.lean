import VerifiedTalmud.Catalog
/-! 71b:5–6. The two coordinates record the social reproach anticipated for abstention and the triggering of her conditional vow. The periods are given for his vow. Where she vowed and he remained silent the passage rejects the analogy, represented by no applicable period from this rule. -/
namespace Talmud.AdornmentAndTheInferenceFromSilence
open Catalog

def paragraph5 : List String := ["ולא", "תתקשט", "ולא", "תאסר", "אם", "כן", "קרו", "לה", "מנוולת"]
def paragraph6 : List String := ["ותתקשט", "ותאסר", "אי", "לב\"ש", "שתי", "שבתות", "אי", "לבית", "הלל", "שבת", "אחת", "הני", "מילי", "היכא", "דאדרה", "איהו", "דסברה", "מירתח", "רתח", "עילואי", "והשתא", "מותיב", "דעתיה", "אבל", "הכא", "דנדרה", "איהי", "ושתיק", "לה", "סברה", "מדאישתק", "מיסנא", "הוא", "דסני", "לי:"]

def words : List String := paragraph5 ++ paragraph6
abbrev consequences (adorns : Bool) := (!adorns,adorns)
abbrev waiting (hisVow shammai : Bool) : Option Nat := if hisVow then some (if shammai then 2 else 1) else none

theorem textualCase (a : Bool) :
    ((words.drop 0).take 9 = ["ולא", "תתקשט", "ולא", "תאסר", "אם", "כן", "קרו", "לה", "מנוולת"] ∧
     (words.drop 9).take 2 = ["ותתקשט", "ותאסר"]) ∧
    ((consequences a).1 ≠ (consequences a).2) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (h : Bool) :
    ((words.drop 11).take 9 = ["אי", "לב\"ש", "שתי", "שבתות", "אי", "לבית", "הלל", "שבת", "אחת"] ∧
     (words.drop 20).take 5 = ["הני", "מילי", "היכא", "דאדרה", "איהו"] ∧
     (words.drop 32).take 6 = ["אבל", "הכא", "דנדרה", "איהי", "ושתיק", "לה"]) ∧
    (waiting h true ≠ waiting h false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.AdornmentAndTheInferenceFromSilence
