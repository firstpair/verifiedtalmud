import VerifiedTalmud.Catalog
/-! 23b:1–4. Assume an ongoing mourning period. Counting adds a day and absence of interruption preserves earlier days. The stylistic explanation permits the same calendar outcome under either view. Compare their predictions for private observance. -/
namespace Talmud.SabbathCountAndPrivateMourning
open Catalog

def paragraph1 : List String := ["יש", "אבילות", "בשבת", "והני", "אמרי", "אין", "אבילות", "בשבת"]
def paragraph2 : List String := ["מאן", "דאמר", "יש", "אבילות", "בשבת", "דקתני", "עולה", "מאן", "דאמר.", "אין", "אבילות", "בשבת", "דקתני", "אינה", "מפסקת"]
def paragraph3 : List String := ["אי", "סלקא", "דעתך", "יש", "אבילות", "בשבת", "השתא", "אבילות", "נהגא", "אפסוקי", "מיבעיא"]
def paragraph4 : List String := ["ואלא", "הא", "קתני", "עולה", "איידי", "דקבעי", "למיתנא", "סיפא", "אינן", "עולים", "תנא", "רישא", "עולה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev credited (prior : Nat) (counts interrupts : Bool) := if interrupts then 0 else if counts then prior + 1 else prior
abbrev privateRites (someMourning privateAct : Bool) := someMourning && privateAct

theorem textualCase (n : Nat) :
    ((words.drop 13).take 2 = ["דקתני", "עולה"] ∧
     (words.drop 17).take 6 = ["אין", "אבילות", "בשבת", "דקתני", "אינה", "מפסקת"]) ∧
    (credited n true false = n + 1 ∧ n < credited n true false) := by
  refine ⟨by decide, ?_⟩
  simp [credited] <;> omega

theorem consequence (p : Bool) :
    ((words.drop 0).take 3 = ["יש", "אבילות", "בשבת"] ∧
     (words.drop 38).take 9 = ["איידי", "דקבעי", "למיתנא", "סיפא", "אינן", "עולים", "תנא", "רישא", "עולה"]) ∧
    (privateRites p true ≠ privateRites (!p) true ∧ privateRites p false = privateRites (!p) false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SabbathCountAndPrivateMourning
