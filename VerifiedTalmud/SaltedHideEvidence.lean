import VerifiedTalmud.Catalog
/-! 32b:1. Model only the hide under discussion. Salting invalidates the inference from an absent trace of blood. -/
namespace Talmud.SaltedHideEvidence
open Catalog

def words : List String := ["אין", "עליו", "קורט", "דם", "מותר", "אמר", "רב", "הונא", "לא", "שנו", "אלא", "שלא", "מלחו", "אבל", "מלחו", "אסור", "אימא", "מלחו", "העברתו:"]

def sufficient (p : Person) (tracePresent salted : Bool) :=
  p = «rav-huna» && !tracePresent && !salted
theorem change (seen : Bool) :
    sufficient «rav-huna» seen false ≠ sufficient «rav-huna» seen true ↔ seen = false := by
  cases seen <;> decide
theorem infer (seen salted : Bool) :
    sufficient «rav-huna» seen salted = true ↔ seen = false ∧ salted = false := by
  cases seen <;> cases salted <;> decide
theorem reason :
    (words.drop 11).take 5 = ["שלא","מלחו","אבל","מלחו","אסור"] ∧
    words.drop 16 = ["אימא","מלחו","העברתו:"] := by decide

end Talmud.SaltedHideEvidence
