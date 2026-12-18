import VerifiedTalmud.Catalog
/-! 67a:2. The first restriction excludes a prophet from this ordinary-speaker case. Hold the audience to one person. Hold the speaker ordinary. Under the aligned reading the second occurrence distinguishes addressing an individual from addressing a multitude. -/
namespace Talmud.TwoUsesOfOrdinaryInTheMishna
open Catalog

def words : List String := ["מתני׳", "המסית", "זה", "הדיוט", "והמסית", "את", "ההדיוט", "אמר", "יש", "יראה", "במקום", "פלוני", "כך", "אוכלת", "כך", "שותה", "כך", "מטיבה", "כך", "מריעה"]

abbrev scope1348 (prophet crowd : Bool) := prophet = false ∧ crowd = false

theorem textualCase (p : Bool) :
    ((words.drop 1).take 3 = ["המסית", "זה", "הדיוט"]) ∧
    (scope1348 p false ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (c : Bool) :
    ((words.drop 4).take 3 = ["והמסית", "את", "ההדיוט"]) ∧
    (scope1348 false c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TwoUsesOfOrdinaryInTheMishna
