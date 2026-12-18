import VerifiedTalmud.Catalog
/-! 48a:1–2. Years and crops need not correspond. Exodus 21:2 gives six years counted as whole years. -/
namespace Talmud.YearsOfCropsAndTheHebrewSlave
open Catalog

def paragraph1 : List String := ["שני", "תבואות", "ימכר", "לך", "פעמים", "שאתה", "מוכר", "שלשה", "תבואות", "בשתי", "שנים"]
def paragraph2 : List String := ["שש", "שנה", "שבעבד", "עברי", "מנלן", "אמר", "קרא", "(שמות", "כא,", "ב)", "שש", "שנים", "יעבוד", "ובשביעית", "ובשביעית", "נמי", "יעבוד"]

def words : List String := paragraph1 ++ paragraph2
abbrev crops2383 (years : Nat) : Nat := years + 1
abbrev slaveYears2383 : Nat := 6

theorem textualCase  :
    ((words.drop 4).take 7 = ["פעמים", "שאתה", "מוכר", "שלשה", "תבואות", "בשתי", "שנים"]) ∧
    (crops2383 2 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 5 = ["שש", "שנה", "שבעבד", "עברי", "מנלן"]) ∧
    (slaveYears2383 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YearsOfCropsAndTheHebrewSlave
