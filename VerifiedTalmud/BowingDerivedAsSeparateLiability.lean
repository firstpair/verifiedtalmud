import VerifiedTalmud.Catalog
/-! 62a:16. The flags mark that the act is bowing and that separate liability for labors is derived from another verse. Where it is not derived elsewhere, bowing is singled out to teach separate liability. Same flags. With no other source, the verse does that work whenever bowing is at issue. -/
namespace Talmud.BowingDerivedAsSeparateLiability
open Catalog

def words : List String := ["אבל", "הכא", "דלא", "נפקא", "ליה", "חילוק", "מלאכות", "מדוכתא", "אחריתי", "דכולי", "עלמא", "השתחואה", "לחלק", "יצאה"]

abbrev separateLiability (bowing derivedElsewhere : Bool) : Bool := bowing && !derivedElsewhere

theorem textualCase (b d : Bool) :
    ((words.drop 11).take 3 = ["השתחואה", "לחלק", "יצאה"]) ∧
    (separateLiability b d = true → d = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

theorem consequence (b : Bool) :
    ((words.drop 2).take 7 = ["דלא", "נפקא", "ליה", "חילוק", "מלאכות", "מדוכתא", "אחריתי"]) ∧
    (separateLiability b false = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BowingDerivedAsSeparateLiability
