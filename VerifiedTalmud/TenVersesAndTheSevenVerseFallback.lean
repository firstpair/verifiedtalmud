import VerifiedTalmud.Catalog
/-! 32a:21. Count Kingship, Remembrance, and Shofar verses separately. A sufficiently large total alone does not ensure the distribution. Use the specific fallback stated by the baraita. Leave other reduced counts unclassified. -/
namespace Talmud.TenVersesAndTheSevenVerseFallback
open Catalog

def words : List String := ["ת\"ש", "דתניא", "אין", "פוחתין", "מעשרה", "מלכיות", "מעשרה", "זכרונות", "מעשרה", "שופרות", "ואם", "אמר", "שבע", "מכולן", "יצא", "כנגד", "שבעה", "רקיעים"]

abbrev fullSet (k r s : Nat) := 10 ≤ k ∧ 10 ≤ r ∧ 10 ≤ s
abbrev sevenEach (k r s : Nat) := k = 7 ∧ r = 7 ∧ s = 7

theorem textualCase (k r s : Nat) :
    ((words.drop 2).take 8 = ["אין", "פוחתין", "מעשרה", "מלכיות", "מעשרה", "זכרונות", "מעשרה", "שופרות"]) ∧
    ((fullSet k r s → 30 ≤ k+r+s) ∧ ¬ fullSet 9 10 11) := by
  refine ⟨by decide, ?_⟩
  unfold fullSet
  omega

theorem consequence (k r s : Nat) :
    ((words.drop 10).take 8 = ["ואם", "אמר", "שבע", "מכולן", "יצא", "כנגד", "שבעה", "רקיעים"]) ∧
    (sevenEach k r s → k+r+s+9 = 30 ∧ ¬ fullSet k r s) := by
  refine ⟨by decide, ?_⟩
  unfold sevenEach fullSet
  omega

end Talmud.TenVersesAndTheSevenVerseFallback
