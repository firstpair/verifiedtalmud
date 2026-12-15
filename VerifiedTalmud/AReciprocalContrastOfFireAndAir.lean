import VerifiedTalmud.Catalog
/-! 127a:11. Model the paired literary examples only, with each class indexed by its native environment. The comparison is restricted to the passage’s two habitats. A mismatch triggers the stated consequence. -/
namespace Talmud.AReciprocalContrastOfFireAndAir
open Catalog

def words : List String := ["יש", "לך", "בריות", "גדלות", "באור", "ויש", "לך", "בריות", "גדלות", "באויר", "שבאור", "אילמלי", "עולות", "לאויר", "מיד", "מתות", "שבאויר", "אילמלי", "יורדות", "לאור", "מיד", "מתות", "מה", "רבו", "מעשיך", "ה'"]

inductive Habitat where | fire | air deriving DecidableEq
abbrev fatalTransfer (origin destination : Habitat) := origin ≠ destination

theorem textualCase  :
    ((words.drop 10).take 6 = ["שבאור", "אילמלי", "עולות", "לאויר", "מיד", "מתות"] ∧
     (words.drop 16).take 6 = ["שבאויר", "אילמלי", "יורדות", "לאור", "מיד", "מתות"]) ∧
    (fatalTransfer .fire .air ∧ fatalTransfer .air .fire) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Habitat) :
    ((words.drop 0).take 10 = ["יש", "לך", "בריות", "גדלות", "באור", "ויש", "לך", "בריות", "גדלות", "באויר"]) ∧
    (fatalTransfer .fire h ∨ fatalTransfer .air h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.AReciprocalContrastOfFireAndAir
