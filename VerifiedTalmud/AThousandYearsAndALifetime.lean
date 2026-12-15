import VerifiedTalmud.Catalog
/-! 8b:8. Lifetime and explicit permanent language receive the special status in this teaching. The two long fixed terms remain distinct from the special permanent category even if they effectively occupy an entire lifetime. -/
namespace Talmud.AThousandYearsAndALifetime
open Catalog

def words : List String := ["ת\"ר", "הריני", "נזיר", "כל", "ימי", "חיי", "הריני", "נזיר", "עולם", "הרי", "זה", "נזיר", "עולם", "אפילו", "מאה", "שנה", "אפילו", "אלף", "שנים", "אין", "זה", "נזיר", "עולם", "אלא", "נזיר", "לעולם:"]

inductive Term where | life | permanent | years (n : Nat)
abbrev special : Term → Bool | .years _ => false | _ => true

theorem textualCase  :
    ((words.drop 3).take 10 = ["כל", "ימי", "חיי", "הריני", "נזיר", "עולם", "הרי", "זה", "נזיר", "עולם"]) ∧
    (special .life = true ∧ special .permanent = special .life) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 10 = ["אפילו", "מאה", "שנה", "אפילו", "אלף", "שנים", "אין", "זה", "נזיר", "עולם"]) ∧
    (special (.years 100) = false ∧ special (.years 1000) ≠ special .life) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AThousandYearsAndALifetime
