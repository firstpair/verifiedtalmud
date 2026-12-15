import VerifiedTalmud.Catalog
/-! 27a:5–6. Under substitution each pair incurs one violation. Under permitted redemption neither pair does. These are competing readings of the same words. Model the proposed preference as selecting a zero-violation reading. Leave Abaye’s dilemma open. -/
namespace Talmud.AbayesTwoBlemishedOfferings
open Catalog

def paragraph5 : List String := ["בעי", "אביי", "היו", "לפניו", "שתי", "בהמות", "של", "קדש", "בעלות", "מום", "ושתי", "בהמות", "של", "חולין", "תמימות", "ואמר", "הרי", "אלו", "תחת", "אלו", "מהו"]
def paragraph6 : List String := ["מי", "אמר", "לאתפוסי", "ולקי", "או", "דלמא", "כל", "היכא", "דאיכא", "היתרא", "לא", "שביק", "איניש", "היתרא", "ועביד", "איסורא"]

def words : List String := paragraph5 ++ paragraph6
abbrev violations (substitution : Bool) (pairs : Nat) := if substitution then pairs else 0

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 15 = ["בעי", "אביי", "היו", "לפניו", "שתי", "בהמות", "של", "קדש", "בעלות", "מום", "ושתי", "בהמות", "של", "חולין", "תמימות"] ∧
     (words.drop 21).take 4 = ["מי", "אמר", "לאתפוסי", "ולקי"]) ∧
    (violations true 2 = 2 ∧ violations false 2 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 16).take 5 = ["הרי", "אלו", "תחת", "אלו", "מהו"] ∧
     (words.drop 25).take 12 = ["או", "דלמא", "כל", "היכא", "דאיכא", "היתרא", "לא", "שביק", "איניש", "היתרא", "ועביד", "איסורא"]) ∧
    (violations s 2 = 0 ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AbayesTwoBlemishedOfferings
