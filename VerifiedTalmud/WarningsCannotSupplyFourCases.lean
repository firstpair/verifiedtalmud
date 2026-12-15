import VerifiedTalmud.Catalog
/-! 4a:9–10. Use two acts and two possible lapses per act in the original count. Full forewarning collapses the distinction within each act. Compare knowledge at the act only, keeping initial and final awareness fixed. -/
namespace Talmud.WarningsCannotSupplyFourCases
open Catalog

def paragraph9 : List String := ["אי", "הכי", "ידיעות", "התראות", "מיבעי", "ליה", "הא", "לא", "קשיא", "תני", "ידיעות", "דהתראות"]
def paragraph10 : List String := ["אי", "הכי", "שתים", "שהן", "ארבע", "תרתי", "הוא", "דהויין", "ותו", "את", "שיש", "בה", "ידיעה", "בתחלה", "וידיעה", "בסוף", "והעלם", "בינתים", "העלמה", "למלקות", "מאי", "עבידתיה", "ותו", "הרי", "זה", "בעולה", "ויורד"]

def words : List String := paragraph9 ++ paragraph10
abbrev casesFor (warning : Bool) := 2 * (if warning then 1 else 2 : Nat)
abbrev compatible (warning lapse : Bool) := !(warning && lapse)

theorem textualCase  :
    ((words.drop 9).take 3 = ["תני", "ידיעות", "דהתראות"] ∧
     (words.drop 12).take 8 = ["אי", "הכי", "שתים", "שהן", "ארבע", "תרתי", "הוא", "דהויין"]) ∧
    (casesFor true = 2 ∧ casesFor false = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    ((words.drop 24).take 6 = ["ידיעה", "בתחלה", "וידיעה", "בסוף", "והעלם", "בינתים"] ∧
     (words.drop 30).take 4 = ["העלמה", "למלקות", "מאי", "עבידתיה"] ∧
     (words.drop 35).take 4 = ["הרי", "זה", "בעולה", "ויורד"]) ∧
    (compatible w true = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WarningsCannotSupplyFourCases
