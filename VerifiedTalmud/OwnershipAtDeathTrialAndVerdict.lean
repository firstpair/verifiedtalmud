import VerifiedTalmud.Catalog
/-! 13b:14–15. Each flag indicates ownership by a responsible party at that stage. Hold other grounds of liability fixed. Require all three positive observations in the revised ownership test. -/
namespace Talmud.OwnershipAtDeathTrialAndVerdict
open Catalog

def paragraph14 : List String := ["וגמר", "הדין", "לא", "בעינן", "הא", "השור", "יסקל", "בגמר", "דין", "הוא", "דכתיב"]
def paragraph15 : List String := ["אלא", "אימא", "עד", "שתהא", "מיתה", "והעמדה", "בדין", "וגמר", "דין", "שוין", "כאחד:"]

def words : List String := paragraph14 ++ paragraph15
abbrev initially (death trial : Bool) := death && trial
abbrev complete (death trial verdict : Bool) := initially death trial && verdict

theorem textualCase (d t v : Bool) :
    ((words.drop 0).take 4 = ["וגמר", "הדין", "לא", "בעינן"] ∧
     (words.drop 7).take 4 = ["בגמר", "דין", "הוא", "דכתיב"]) ∧
    ((initially d t ≠ complete d t v) ↔ d = true ∧ t = true ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases t <;> cases v <;> decide

theorem consequence (t : Bool) :
    ((words.drop 13).take 9 = ["עד", "שתהא", "מיתה", "והעמדה", "בדין", "וגמר", "דין", "שוין", "כאחד:"]) ∧
    (complete true t true = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.OwnershipAtDeathTrialAndVerdict
