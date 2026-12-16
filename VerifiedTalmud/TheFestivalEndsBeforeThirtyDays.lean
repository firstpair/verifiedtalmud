import VerifiedTalmud.Catalog
/-! 79b:19. For a purchase fewer than thirty days ago the proposed calculation leaves a positive balance. The festival endpoint cancels the unused interval. The two calculations differ exactly while days remain on the purchase clock. -/
namespace Talmud.TheFestivalEndsBeforeThirtyDays
open Catalog

def words : List String := ["דסד\"א", "דאי", "נפק", "ליה", "רגל", "ומכי", "זבנה", "עד", "השתא", "אכתי", "לא", "מלו", "ליה", "תלתין", "יומין", "לא", "נימא", "תלתין", "משרא", "שרי", "ליה", "לשהויי", "אלא", "כיון", "דנפק", "ליה", "רגל", "לא", "מבעי", "ליה", "לשהויי"]

abbrev remaining143 (elapsed : Nat) (ended : Bool) := if ended then 0 else 30 - elapsed

theorem textualCase (e : Nat) :
    ((words.drop 5).take 10 = ["ומכי", "זבנה", "עד", "השתא", "אכתי", "לא", "מלו", "ליה", "תלתין", "יומין"]) ∧
    (e < 30 → 0 < remaining143 e false ∧ e + remaining143 e false = 30) := by
  refine ⟨by decide, ?_⟩
  simp [remaining143]; omega

theorem consequence (e : Nat) :
    ((words.drop 15).take 7 = ["לא", "נימא", "תלתין", "משרא", "שרי", "ליה", "לשהויי"] ∧
     (words.drop 23).take 8 = ["כיון", "דנפק", "ליה", "רגל", "לא", "מבעי", "ליה", "לשהויי"]) ∧
    (remaining143 e true ≠ remaining143 e false ↔ e < 30) := by
  refine ⟨by decide, ?_⟩
  simp [remaining143]; omega

end Talmud.TheFestivalEndsBeforeThirtyDays
