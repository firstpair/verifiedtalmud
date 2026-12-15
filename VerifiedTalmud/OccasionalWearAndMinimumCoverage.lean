import VerifiedTalmud.Catalog
/-! 41a:1–2. Fix occasional adult use and vary the two components of coverage for a child. Compare the two rules on undersized garments made of a prohibited mixture. -/
namespace Talmud.OccasionalWearAndMinimumCoverage
open Catalog

def paragraph1 : List String := ["והגדול", "יוצא", "בה", "דרך", "עראי", "חייבת", "בציצית", "אין", "הקטן", "מתכסה", "בו", "ראשו", "ורובו", "אע\"פ", "שהגדול", "יוצא", "בה", "עראי", "פטורה", "וכן", "לענין", "כלאים"]
def paragraph2 : List String := ["והוינן", "בה", "מאי", "וכן", "לענין", "כלאים", "אילימא", "וכן", "לענין", "איסורא", "דכלאים", "והא", "אנן", "תנן", "אין", "עראי", "בכלאים"]

def words : List String := paragraph1 ++ paragraph2
abbrev fringes (head majority : Bool) := head && majority
abbrev prohibitedMix (mixed _occasional : Bool) := mixed

theorem textualCase (h m : Bool) :
    ((words.drop 7).take 12 = ["אין", "הקטן", "מתכסה", "בו", "ראשו", "ורובו", "אע\"פ", "שהגדול", "יוצא", "בה", "עראי", "פטורה"]) ∧
    (fringes h m = false ↔ h = false ∨ m = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases m <;> decide

theorem consequence (h m : Bool) :
    ((words.drop 36).take 3 = ["אין", "עראי", "בכלאים"]) ∧
    (fringes h m ≠ prohibitedMix true true ↔ h = false ∨ m = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases m <;> decide

end Talmud.OccasionalWearAndMinimumCoverage
