import VerifiedTalmud.Catalog
/-! 79b:12. The original is recovered after designation of its replacement. In this case only the initial offering is accompanied by loaves. Each of offspring, replacement and substitute independently excludes a second bread obligation in the enumerated cases. -/
namespace Talmud.WhichThankOfferingCarriesTheBread
open Catalog

def words : List String := ["מתני׳", "ולד", "תודה", "ותמורתה", "הפריש", "תודה", "ואבדה", "והפריש", "אחרת", "תחתיה", "אינה", "טעונה", "לחם", "שנאמר", "(ויקרא", "ז,", "יב)", "והקריב", "על", "זבח", "התודה", "התודה", "טעונה", "לחם", "ולא", "ולדה", "ולא", "חילופה", "ולא", "תמורתה", "טעונין", "לחם:"]

abbrev breadDue120 (offspring replacement substitute : Bool) := !(offspring || replacement || substitute)

theorem textualCase  :
    ((words.drop 1).take 3 = ["ולד", "תודה", "ותמורתה"] ∧
     (words.drop 4).take 9 = ["הפריש", "תודה", "ואבדה", "והפריש", "אחרת", "תחתיה", "אינה", "טעונה", "לחם"]) ∧
    (breadDue120 false false false = true ∧ breadDue120 false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c : Bool) :
    ((words.drop 21).take 11 = ["התודה", "טעונה", "לחם", "ולא", "ולדה", "ולא", "חילופה", "ולא", "תמורתה", "טעונין", "לחם:"]) ∧
    (breadDue120 a b c = true ↔ a = false ∧ b = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.WhichThankOfferingCarriesTheBread
