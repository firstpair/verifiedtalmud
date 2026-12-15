import VerifiedTalmud.Catalog
/-! 24a:11. Use Rav Nahman bar Yitzhak’s reading of the mishna as a covered case. Hold the other conditions for recitation fixed. The two readings differ only as to whether the uncovered case would also be allowed. -/
namespace Talmud.TheCoveredCaseInTheMishna
open Catalog

def words : List String := ["תרגמה", "רב", "נחמן", "בר", "יצחק", "כגון", "שהיו", "פניה", "טוחות", "בקרקע:"]

abbrev compatible (covered allowUncovered : Bool) := covered || allowUncovered

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 1).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 5).take 5 = ["כגון", "שהיו", "פניה", "טוחות", "בקרקע:"]) ∧
    (compatible true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 0).take 5 = ["תרגמה", "רב", "נחמן", "בר", "יצחק"] ∧
     (words.drop 8).take 2 = ["טוחות", "בקרקע:"]) ∧
    (compatible c true ≠ compatible c false ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheCoveredCaseInTheMishna
