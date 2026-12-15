import VerifiedTalmud.Catalog
/-! 23b:12. By the verbal analogy of burning: what is burned on the altar does not nullify its like; flags: both are burned, same kind. The remainder, also called a burning, does not nullify the handful. -/
namespace Talmud.HandfulAndRemainderDoNotNullify
open Catalog

def words : List String := ["מה", "הקטרה", "האמורה", "בקומץ", "אין", "הקומץ", "מבטל", "את", "חבירו", "אף", "הקטרה", "האמורה", "בשירים", "אין", "שירים", "מבטלין", "את", "הקומץ"]

abbrev nullified (bothBurned sameKind : Bool) : Bool := !bothBurned && sameKind

theorem textualCase  :
    ((words.drop 4).take 5 = ["אין", "הקומץ", "מבטל", "את", "חבירו"]) ∧
    (nullified true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 9).take 9 = ["אף", "הקטרה", "האמורה", "בשירים", "אין", "שירים", "מבטלין", "את", "הקומץ"]) ∧
    (nullified true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.HandfulAndRemainderDoNotNullify
