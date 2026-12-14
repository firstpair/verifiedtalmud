import VerifiedTalmud.Catalog
/-! 11b:6–7. Widths are in cubits. The Gemara concludes that the ten-cubit limit was stated for a frame set at the side. -/
namespace Talmud.TenCubitOpening
open Catalog

def paragraph6 : List String := ["במאי", "עסקינן", "אילימא", "על", "גבן", "יותר", "מעשר", "אסור", "והתניא", "היו", "שם", "קנין", "הדוקרנין", "ועשה", "להן", "פיאה", "מלמעלה", "אפי'", "ביותר", "מעשר", "מותר"]
def paragraph7 : List String := ["אלא", "לאו", "מן", "הצד", "וקאמר", "ליה", "בעשר", "מותר", "יותר", "מעשר", "אסור", "שמע", "מינה:"]

def words : List String := paragraph6 ++ paragraph7
abbrev sideAllowed (width : Nat) := decide (width ≤ 10)
abbrev topAllowed (_width : Nat) := true

theorem textualCase (w : Nat) :
    ((words.drop 13).take 8 = ["ועשה", "להן", "פיאה", "מלמעלה", "אפי'", "ביותר", "מעשר", "מותר"]) ∧
    (topAllowed w = true) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (w : Nat) :
    ((words.drop 27).take 5 = ["בעשר", "מותר", "יותר", "מעשר", "אסור"]) ∧
    (sideAllowed w ≠ topAllowed w ↔ 10 < w) := by
  refine ⟨by decide, ?_⟩
  simp [sideAllowed, topAllowed]

end Talmud.TenCubitOpening
