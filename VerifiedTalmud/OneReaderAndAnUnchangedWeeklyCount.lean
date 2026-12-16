import VerifiedTalmud.Catalog
/-! 31a:1–2. Treat each entry as the reader of one part. Requiring one reader throughout forces both identifiers to agree. Shabbat afternoon, Monday and Thursday use the regular order without consuming a weekly portion. -/
namespace Talmud.OneReaderAndAnUnchangedWeeklyCount
open Catalog

def paragraph1 : List String := ["ברכות", "וקללות", "אין", "מפסיקין", "בקללות", "אלא", "אחד", "קורא", "את", "כולן"]
def paragraph2 : List String := ["בשני", "ובחמישי", "בשבת", "במנחה", "קורין", "כסדרן", "ואין", "עולים", "להם", "מן", "החשבון"]

def words : List String := paragraph1 ++ paragraph2
abbrev uninterrupted116 (readers : List Nat) := ∃ r, readers ≠ [] ∧ ∀ i ∈ readers, i = r
abbrev interim116 (n : Nat) := n

theorem textualCase (a b : Nat) :
    ((words.drop 2).take 8 = ["אין", "מפסיקין", "בקללות", "אלא", "אחד", "קורא", "את", "כולן"]) ∧
    (uninterrupted116 [a,b] ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  simp [uninterrupted116]; grind

theorem consequence (n : Nat) :
    ((words.drop 10).take 11 = ["בשני", "ובחמישי", "בשבת", "במנחה", "קורין", "כסדרן", "ואין", "עולים", "להם", "מן", "החשבון"]) ∧
    (interim116 (interim116 (interim116 n)) = n) := by
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.OneReaderAndAnUnchangedWeeklyCount
