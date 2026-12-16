import VerifiedTalmud.Catalog
/-! 37b:5. The alternative argument tests a reading admitting every otherwise relevant defect regardless of duration. Treat lameness and blindness here as permanent exemplars. Only temporary defects distinguish the competing readings. -/
namespace Talmud.LameAndBlindAsExamples
open Catalog

def words : List String := ["איבעית", "אימא", "א\"כ", "פסח", "ועור", "למה", "לי:"]

abbrev qualifies537 (broad permanent : Bool) := broad || permanent

theorem textualCase (p : Bool) :
    ((words.drop 0).take 3 = ["איבעית", "אימא", "א\"כ"]) ∧
    (qualifies537 true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 3).take 4 = ["פסח", "ועור", "למה", "לי:"]) ∧
    (qualifies537 true p ≠ qualifies537 false p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.LameAndBlindAsExamples
