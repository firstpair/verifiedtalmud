import VerifiedTalmud.Catalog
/-! 11b:16. The duration flag is relevant only if seclusion occurred. Fix the first marriage. The flag marks application of this particular baraita in its stated cases only. -/
namespace Talmud.TheSecondHusbandsClaimAndWitnesses
open Catalog

def words : List String := ["ת\"ר", "כנסה", "ראשון", "לשום", "נישואין", "ויש", "לה", "עדים", "שלא", "נסתרה", "אי", "נמי", "נסתרה", "ולא", "שהתה", "כדי", "ביאה", "אין", "השני", "יכול", "לטעון", "טענת", "בתולים", "שהרי", "כנסה", "ראשון"]

abbrev testimony58 (secluded sufficient : Bool) := !secluded || !sufficient
abbrev barred58 (firstMarriage evidence : Bool) := firstMarriage && evidence

theorem textualCase (s d : Bool) :
    ((words.drop 5).take 12 = ["ויש", "לה", "עדים", "שלא", "נסתרה", "אי", "נמי", "נסתרה", "ולא", "שהתה", "כדי", "ביאה"]) ∧
    (testimony58 s d = true ↔ s = false ∨ (s = true ∧ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem consequence (s d : Bool) :
    ((words.drop 17).take 9 = ["אין", "השני", "יכול", "לטעון", "טענת", "בתולים", "שהרי", "כנסה", "ראשון"]) ∧
    (testimony58 s d = true → barred58 true (testimony58 s d) = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

end Talmud.TheSecondHusbandsClaimAndWitnesses
