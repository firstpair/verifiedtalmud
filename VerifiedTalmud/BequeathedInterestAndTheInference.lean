import VerifiedTalmud.Catalog
/-! 62a:3. Vary the proposed duty on the original taker while fixing the heirs’ knowledge. Assume known interest throughout. The father’s duty is an inference raised in objection. -/
namespace Talmud.BequeathedInterestAndTheInference
open Catalog

def words : List String := ["מיתיבי", "הניח", "להם", "אביהם", "מעות", "של", "רבית", "אע\"פ", "שיודעים", "שהן", "של", "רבית", "אינן", "חייבין", "להחזירן", "הא", "אביהן", "חייב", "להחזיר"]

abbrev mustReturn (inferDuty father knows : Bool) := inferDuty && father && knows

theorem textualCase (d : Bool) :
    ((words.drop 7).take 8 = ["אע\"פ", "שיודעים", "שהן", "של", "רבית", "אינן", "חייבין", "להחזירן"]) ∧
    (mustReturn d false true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 15).take 4 = ["הא", "אביהן", "חייב", "להחזיר"]) ∧
    (mustReturn d true true ≠ mustReturn d false true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BequeathedInterestAndTheInference
