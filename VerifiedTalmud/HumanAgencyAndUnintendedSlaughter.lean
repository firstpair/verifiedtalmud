import VerifiedTalmud.Catalog
/-! 31a:12–13. Isolate the Mishnah’s agency requirement with all other eligibility conditions fixed. Compare the inference here with a hypothetical stricter test. -/
namespace Talmud.HumanAgencyAndUnintendedSlaughter
open Catalog

def paragraph12 : List String := ["מתני׳", "נפלה", "סכין", "ושחטה", "אע\"פ", "ששחטה", "כדרכה", "פסולה", "שנאמר", "(דברים", "כז,", "ז)", "וזבחת", "ואכלת", "מה", "שאתה", "זובח", "אתה", "אוכל:"]
def paragraph13 : List String := ["גמ׳", "טעמא", "דנפלה", "הא", "הפילה", "הוא", "כשרה", "ואע\"ג", "דלא", "מיכוין"]

def words : List String := paragraph12 ++ paragraph13
abbrev byAct (standard human : Bool) := standard && human
abbrev byIntent (standard human intent : Bool) := byAct standard human && intent

theorem textualCase (s : Bool) :
    ((words.drop 1).take 7 = ["נפלה", "סכין", "ושחטה", "אע\"פ", "ששחטה", "כדרכה", "פסולה"] ∧
     (words.drop 14).take 5 = ["מה", "שאתה", "זובח", "אתה", "אוכל:"]) ∧
    (byAct s false = false ∧ byAct s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s h i : Bool) :
    ((words.drop 22).take 7 = ["הא", "הפילה", "הוא", "כשרה", "ואע\"ג", "דלא", "מיכוין"]) ∧
    (byAct s h ≠ byIntent s h i ↔ s = true ∧ h = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> cases i <;> decide

end Talmud.HumanAgencyAndUnintendedSlaughter
